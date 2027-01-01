"""theia_communities.adapters.fixtures -- Offline deterministic mini-fixtures & certification suite for all 17 adapters."""
from __future__ import annotations

from collections import Counter, defaultdict
import csv
from datetime import datetime, timezone
from fractions import Fraction
import io
from typing import Any, Mapping

from theia_dynamics.core.schema import TheiaRefusal, theia_check
from ..schema import parse_telemetry_stream_strict
from ._common import AdaptedStream, DAY, ENRON_WINDOW, TELEMETRY_ADAPTERS_VERSION, WEEK, _utc_ts
from .civic_commons import (
    adapt_bitcoin_trust_network,
    adapt_dannenberg_group,
    adapt_htg_group,
    adapt_polycentric_crypto_crisis,
    adapt_stackexchange_knowledge_commons,
    adapt_wiki_rfa,
    htg_label_manifest,
    iter_htg_rows,
    iter_wiki_rfa_records,
)
from .email_org import (
    EmailMessage,
    _enron_from_csv_text,
    adapt_cga_conversation,
    adapt_email_messages,
    utterance_from_convokit,
)
from .github_asfi import adapt_asfi_podling, adapt_github_slices
from .ocel_erp import (
    adapt_bpic15_municipality_ocel,
    adapt_bpic17_loan_underwriting_ocel,
    adapt_bpic19_p2p_supply_ocel,
    adapt_hospital_sepsis_xes,
)
from .servicenow_xes import adapt_bpic13_volvo_incidents_xes, adapt_servicenow_incident_csv


_TEXT_SENTINEL = "SENTINEL_TEXT_MUST_NOT_CROSS_THE_VEIL"


def build_adapter_mini_fixtures() -> dict[str, dict[str, Any]]:
    """Raw-format mini samples for all four adapter families (each embeds a text sentinel that must never cross)."""
    gh = {
        "repo": "demo/proj",
        "window": ["2014-01-01", "2014-12-31"],
        "issues": [
            {"number": 1, "created_at": "2014-01-02T10:00:00Z", "closed_at": "2014-01-05T10:00:00Z", "user": "newbie",
             "user_type": "User", "author_association": "NONE", "is_pr": True, "merged_at": "2014-01-05T10:00:00Z",
             "comments": 2, "body": _TEXT_SENTINEL},
            {"number": 2, "created_at": "2014-01-03T10:00:00Z", "closed_at": "2014-02-20T10:00:00Z", "user": "dev1",
             "user_type": "User", "author_association": "CONTRIBUTOR", "is_pr": True, "merged_at": None, "comments": 2},
            {"number": 3, "created_at": "2014-01-04T10:00:00Z", "closed_at": None, "user": "lonely",
             "user_type": "User", "author_association": "NONE", "is_pr": False, "merged_at": None, "comments": 0},
            {"number": 4, "created_at": "2014-01-04T11:00:00Z", "closed_at": None, "user": "ci-bot",
             "user_type": "Bot", "author_association": "NONE", "is_pr": False, "merged_at": None, "comments": 0},
        ],
        "comments": [
            {"id": 11, "number": 1, "created_at": "2014-01-03T10:00:00Z", "user": "core1", "user_type": "User",
             "author_association": "MEMBER", "body": _TEXT_SENTINEL},
            {"id": 12, "number": 1, "created_at": "2014-01-04T10:00:00Z", "user": "newbie", "user_type": "User",
             "author_association": "NONE"},
            {"id": 21, "number": 2, "created_at": "2014-01-03T12:00:00Z", "user": "dev2", "user_type": "User",
             "author_association": "COLLABORATOR"},
            {"id": 22, "number": 2, "created_at": "2014-01-04T12:00:00Z", "user": "core1", "user_type": "User",
             "author_association": "OWNER"},
            {"id": 23, "number": 2, "created_at": "2014-01-04T13:00:00Z", "user": "ci-bot", "user_type": "Bot",
             "author_association": "NONE"},
        ],
    }
    enron_csv = (
        "unix_ts,from,to,cc,bcc,custodian,message_id\n"
        "946800000,a@enron.com,b@enron.com,,,a-x,m1\n"
        "946803600,b@enron.com,a@enron.com,,,b-y,m2\n"
        "946803600,b@enron.com,a@enron.com,,,a-x,m2\n"
        "946807200,a@enron.com,b@enron.com;c@enron.com;d@enron.com,e@enron.com,,a-x,m3\n"
        "946900000,c@enron.com,d@enron.com,,,c-z,m4\n"
        "946900001,d@enron.com,c@enron.com,,,d-w,m5\n"
        "946900002,e@enron.com,a@enron.com,,,e-v,m6\n"
        "100,a@enron.com,b@enron.com,,,a-x,m0\n"
    )
    eu_txt = "0 1 10\n0 2 10\n0 3 10\n1 0 50\n2 3 100\n3 2 4000\n"
    eu_labels = "0 1\n1 1\n2 2\n3 2\n"
    rfa = (
        "SRC:Alice\nTGT:Cand\nVOT:1\nRES:1\nYEA:2005\nDAT:19:53, 25 January 2005\nTXT:" + _TEXT_SENTINEL + "\n\n"
        "SRC:Bob\nTGT:Cand\nVOT:-1\nRES:1\nYEA:2005\nDAT:20:10, 25 January 2005\nTXT:no\n\n"
        "SRC:Carol\nTGT:Cand\nVOT:0\nRES:1\nYEA:2005\nDAT:21:00, 26 January 2005\nTXT:\n\n"
        "SRC:Cand\nTGT:Alice\nVOT:1\nRES:-1\nYEA:2006\nDAT:09:00, 3 Feb 2006\nTXT:\n\n"
        "SRC:Bad\nTGT:Alice\nVOT:1\nRES:-1\nYEA:2006\nDAT:garbled\nTXT:\n"
    )
    cga = [
        {"id": "u0", "conversation_id": "u0", "speaker": "A", "reply-to": None, "timestamp": 1000.0,
         "text": _TEXT_SENTINEL, "meta": {"is_section_header": True, "comment_has_personal_attack": False}},
        {"id": "u1", "conversation_id": "u0", "speaker": "A", "reply-to": "u0", "timestamp": 1100.0,
         "text": _TEXT_SENTINEL, "meta": {"is_section_header": False, "comment_has_personal_attack": False}},
        {"id": "u2", "conversation_id": "u0", "speaker": "B", "reply-to": "u1", "timestamp": 1200.0,
         "text": "x", "meta": {"is_section_header": False, "comment_has_personal_attack": False}},
        {"id": "u3", "conversation_id": "u0", "speaker": "A", "reply-to": "u2", "timestamp": 1300.0,
         "text": "y", "meta": {"is_section_header": False, "comment_has_personal_attack": True}},
        {"id": "u4", "conversation_id": "u0", "speaker": "C", "reply-to": "u3", "timestamp": 9000.0,
         "text": "z", "meta": {"is_section_header": False, "comment_has_personal_attack": False}},
    ]
    htg_lines = ["\"header note " + _TEXT_SENTINEL + "\",,", "note,,", ",,",
                 "sessionid,groupid,mgroupid,subjectid,p,secseq,city,period,senderscontribution,otherscontribution,"
                 "punishment,recpun,civic,ruleoflaw,female,age,numknown,singlechild,ageu21,urbanbackground,"
                 "middleclass,membership"]
    contribs = {1: {"1": 20, "2": 10, "3": 0, "4": 20}, 2: {"1": 20, "2": 5, "3": 0, "4": 10},
                3: {"1": 5, "2": 0, "3": 0, "4": 0}, 4: {"1": 0, "2": 0, "3": 0, "4": 5}}
    puns = {(1, "1", "3"): 3, (1, "3", "1"): 2, (2, "3", "1"): 4, (2, "1", "3"): 1}
    for t, cs in contribs.items():
        for s in ["1", "2", "3", "4"]:
            for o in [x for x in ["1", "2", "3", "4"] if x != s]:
                htg_lines.append(
                    f"S1,G1,G1,{s},P-experiment,0,Testville,{t},{cs[s]},{cs[o]},{puns.get((t, s, o), 0)},0,"
                    "0,0,0,20,0,0,1,0,0,0")
    asfi_fx = {
        "podling_id": "999",
        "email_rows": [
            (_utc_ts(2014, 2, 1), "AliceDev", "NewUser"),
            (_utc_ts(2014, 2, 2), "NewUser", "AliceDev"),
            (_utc_ts(2014, 2, 3), "BobDev", "AliceDev"),
            (_utc_ts(2014, 2, 3), "JiraBot99", "AliceDev"),
            (_utc_ts(2014, 2, 10), "NewUser", "BobDev"),
        ],
        "commit_rows": [
            (_utc_ts(2014, 1, 15), "AliceDev", "core/Engine.java"),
            (_utc_ts(2014, 1, 16), "AliceDev", "core/Parser.java"),
            (_utc_ts(2014, 1, 20), "BobDev", "ui/View.xml"),
            (_utc_ts(2014, 3, 15), "AliceDev", "core/Engine.java"),
        ],
    }
    return {
        "github": {"raw": gh},
        "enron": {"raw": enron_csv},
        "eu_core": {"raw": eu_txt, "labels": eu_labels},
        "wiki_rfa": {"raw": rfa},
        "cga": {"raw": cga},
        "htg": {"raw": "\n".join(htg_lines) + "\n"},
        "asfi": {"raw": asfi_fx},
        "dannenberg": {
            "raw": [
                {
                    "session_id": "S1", "group_id": "G1", "subject_id": "1", "period": 1, "endogenous": True,
                    "endowment_a": 10, "endowment_b": 10, "vote_game": 2, "chosen_game": 2,
                    "group_size": 3, "curr_group_size": 2,
                    "contributions": [10, 10, 10, 10, 10], "ostracized": [0, 0, 0, 0, 0],
                },
                {
                    "session_id": "S1", "group_id": "G1", "subject_id": "2", "period": 1, "endogenous": True,
                    "endowment_a": 10, "endowment_b": 10, "vote_game": 2, "chosen_game": 2,
                    "group_size": 3, "curr_group_size": 2,
                    "contributions": [8, 9, 10, 10, 10], "ostracized": [0, 0, 0, 0, 0],
                },
                {
                    "session_id": "S1", "group_id": "G1", "subject_id": "3", "period": 1, "endogenous": True,
                    "endowment_a": 10, "endowment_b": 10, "vote_game": 1, "chosen_game": 2,
                    "group_size": 3, "curr_group_size": 2,
                    "contributions": [0, 0, -99, -99, -99], "ostracized": [0, 1, 0, 0, 0],
                },
            ],
        },
        "bitcoin_trust": {
            "raw": [
                {"ts": _utc_ts(2013, 1, 2), "source": "u1", "target": "u2", "rating": 5},
                {"ts": _utc_ts(2013, 1, 3), "source": "u2", "target": "u1", "rating": 5},
                {"ts": _utc_ts(2013, 1, 4), "source": "u1", "target": "u3", "rating": 3},
                {"ts": _utc_ts(2013, 1, 10), "source": "u1", "target": "u2", "rating": -10},
            ],
        },
        "hospital_sepsis": {
            "raw": [
                {
                    "case_id": "C1",
                    "events": [
                        (_utc_ts(2014, 5, 1) + 0, "ER Registration", "ward_A"),
                        (_utc_ts(2014, 5, 1) + 600, "ER Sepsis Triage", "ward_C"),
                        (_utc_ts(2014, 5, 1) + 1200, "CRP", "ward_B"),
                        (_utc_ts(2014, 5, 1) + 14400, "IV Antibiotics", "ward_E"),
                        (_utc_ts(2014, 5, 1) + 40000, "Admission NC", "ward_F"),
                    ],
                },
            ],
        },
        "polycentric_crypto": {
            "raw": [
                {
                    "case_id": "CH_FX1",
                    "attack_ts": _utc_ts(2024, 3, 1),
                    "is_cross_chain": True,
                    "events": [
                        {
                            "ts": _utc_ts(2024, 3, 1) + 300,
                            "event_family": "IP",
                            "event_stage": "EXECUTED",
                            "actor_type": "SLEUTH",
                            "recipient_type": "PROJECT",
                            "receipt_confirmed": "1",
                            "execution_confirmed": "1",
                        },
                        {
                            "ts": _utc_ts(2024, 3, 1) + 900,
                            "event_family": "IS",
                            "event_stage": "ACKNOWLEDGED",
                            "actor_type": "PROJECT",
                            "recipient_type": "EXCHANGE",
                            "receipt_confirmed": "1",
                            "execution_confirmed": "1",
                        },
                        {
                            "ts": _utc_ts(2024, 3, 1) + 1800,
                            "event_family": "PI",
                            "event_stage": "EXECUTED",
                            "actor_type": "EXCHANGE",
                            "recipient_type": "PROJECT",
                            "receipt_confirmed": "1",
                            "execution_confirmed": "1",
                        },
                        {
                            "ts": _utc_ts(2024, 3, 1) + 3600,
                            "event_family": "IS",
                            "event_stage": "ANNOUNCED",
                            "actor_type": "PROJECT",
                            "recipient_type": "NA",
                            "receipt_confirmed": "0",
                            "execution_confirmed": "0",
                        },
                    ],
                },
            ],
        },
        "bpic15_municipality": {
            "raw": [
                {
                    "case_id": "M1_case_101",
                    "includes_subcases": True,
                    "steps": [
                        {
                            "ts": _utc_ts(2012, 6, 1),
                            "event_code": "01_HOOFD_010",
                            "resource_id": "M1_res_10",
                            "dept_id": "M1_dept_10",
                            "includes_subcases": True,
                            "due_breached": False,
                        },
                        {
                            "ts": _utc_ts(2012, 6, 3),
                            "event_code": "08_AWB45_020_1",
                            "resource_id": "M1_res_20",
                            "dept_id": "M1_dept_20",
                            "includes_subcases": True,
                            "due_breached": False,
                        },
                        {
                            "ts": _utc_ts(2012, 6, 10),
                            "event_code": "07_OPS_010",
                            "resource_id": "M1_res_30",
                            "dept_id": "M1_dept_20",
                            "includes_subcases": True,
                            "due_breached": True,
                        },
                        {
                            "ts": _utc_ts(2012, 7, 25),
                            "event_code": "04_BPT_005",
                            "resource_id": "M1_res_40",
                            "dept_id": "M1_dept_30",
                            "includes_subcases": True,
                            "due_breached": False,
                        },
                    ],
                },
            ],
        },
        "servicenow_incident": {
            "raw": [
                {
                    "incident_id": "INC_FX_1",
                    "steps": [
                        {"ts": _utc_ts(2016, 3, 1) + 0, "incident_state": "New", "assignment_group": "grp_L1", "assigned_to": "grp_L1", "layer_rank": 0, "has_problem_link": False},
                        {"ts": _utc_ts(2016, 3, 1) + 1800, "incident_state": "Active", "assignment_group": "grp_L2", "assigned_to": "ag_10", "layer_rank": 1, "has_problem_link": False},
                        {"ts": _utc_ts(2016, 3, 1) + 5400, "incident_state": "Awaiting User Info", "assignment_group": "grp_L2", "assigned_to": "ag_10", "layer_rank": 1, "has_problem_link": False},
                        {"ts": _utc_ts(2016, 3, 2) + 0, "incident_state": "Active", "assignment_group": "grp_HUB", "assigned_to": "ag_99", "layer_rank": 2, "has_problem_link": True},
                    ],
                },
            ],
        },
        "bpic13_volvo": {
            "raw": [
                {
                    "case_id": "VOLVO_FX_1",
                    "steps": [
                        {"ts": _utc_ts(2012, 4, 1) + 0, "concept": "Accepted", "transition": "In Progress", "support_group": "vgrp_1st", "layer_rank": 0},
                        {"ts": _utc_ts(2012, 4, 1) + 900, "concept": "Queued", "transition": "Awaiting Assignment", "support_group": "vgrp_2nd", "layer_rank": 1},
                        {"ts": _utc_ts(2012, 4, 1) + 3600, "concept": "Accepted", "transition": "Wait - User", "support_group": "vgrp_2nd", "layer_rank": 1},
                        {"ts": _utc_ts(2012, 4, 2) + 0, "concept": "Accepted", "transition": "In Progress", "support_group": "vgrp_3rd", "layer_rank": 2},
                    ],
                },
            ],
        },
        "stackexchange_commons": {
            "raw": [
                {"ts": _utc_ts(2013, 5, 1) + 0, "src": "mo_10", "tgt": "mo_200", "kind": "c2q"},
                {"ts": _utc_ts(2013, 5, 1) + 1200, "src": "mo_11", "tgt": "mo_201", "kind": "a2q"},
                {"ts": _utc_ts(2013, 5, 1) + 2400, "src": "mo_12", "tgt": "mo_11", "kind": "c2a"},
                {"ts": _utc_ts(2013, 5, 1) + 3600, "src": "mo_201", "tgt": "mo_11", "kind": "a2q"},
            ],
        },
        "bpic17_loan": {
            "raw": [
                {
                    "case_id": "Application_FX1",
                    "steps": [
                        {"ts": _utc_ts(2016, 2, 1) + 0, "event_type": "A_Create Application", "origin_layer": 0, "resource_id": "uw_1", "offer_id": "", "lifecycle": "COMPLETE"},
                        {"ts": _utc_ts(2016, 2, 1) + 1800, "event_type": "O_Create Offer", "origin_layer": 1, "resource_id": "uw_2", "offer_id": "Offer_1", "lifecycle": "COMPLETE"},
                        {"ts": _utc_ts(2016, 2, 1) + 3600, "event_type": "O_Create Offer", "origin_layer": 1, "resource_id": "uw_2", "offer_id": "Offer_2", "lifecycle": "COMPLETE"},
                        {"ts": _utc_ts(2016, 2, 2) + 0, "event_type": "A_Incomplete", "origin_layer": 0, "resource_id": "uw_3", "offer_id": "", "lifecycle": "COMPLETE"},
                    ],
                },
            ],
        },
        "bpic19_p2p": {
            "raw": [
                {
                    "case_id": "4500_0010",
                    "requires_3way_gr": True,
                    "steps": [
                        {"ts": _utc_ts(2018, 6, 1) + 0, "event_type": "Vendor creates invoice", "actor_id": "vend_1", "spend_group": "p2p_0", "layer_rank": 0},
                        {"ts": _utc_ts(2018, 6, 2) + 0, "event_type": "Create Purchase Order Item", "actor_id": "buyer_1", "spend_group": "p2p_0", "layer_rank": 1},
                        {"ts": _utc_ts(2018, 6, 3) + 0, "event_type": "Change Price", "actor_id": "buyer_1", "spend_group": "p2p_0", "layer_rank": 1},
                        {"ts": _utc_ts(2018, 6, 5) + 0, "event_type": "Record Goods Receipt", "actor_id": "sys_0", "spend_group": "p2p_0", "layer_rank": 1},
                    ],
                },
            ],
        },
    }


def _eu_from_text(edges: str, labels: str) -> tuple[list[EmailMessage], dict[str, str]]:
    groups: dict[tuple[int, str], list[str]] = defaultdict(list)
    for line in edges.splitlines():
        p = line.split()
        if len(p) >= 3:
            groups[(int(p[2]), p[0])].append(p[1])
    base = _utc_ts(2003, 10, 1)
    msgs = [EmailMessage(ts=base + ts, sender=f"eu{s}", recipients=tuple(f"eu{r}" for r in rs))
            for (ts, s), rs in groups.items()]
    gmap = {f"eu{p[0]}": f"dept{p[1]}" for p in (l.split() for l in labels.splitlines()) if len(p) >= 2}
    return msgs, gmap


def run_adapter_on_fixture(name: str, fx: Mapping[str, Any]) -> AdaptedStream:
    raw = fx["raw"]
    if name == "github":
        return adapt_github_slices([raw], stream_id="fx_github")
    if name == "enron":
        msgs, _ = _enron_from_csv_text(raw)
        return adapt_email_messages(msgs, stream_id="fx_enron")
    if name == "eu_core":
        msgs, gmap = _eu_from_text(raw, fx["labels"])
        return adapt_email_messages(msgs, stream_id="fx_eu", group_of=gmap)
    if name == "wiki_rfa":
        return adapt_wiki_rfa(list(iter_wiki_rfa_records(raw.splitlines(), with_outcome=False)), stream_id="fx_rfa")
    if name == "cga":
        return adapt_cga_conversation([utterance_from_convokit(o) for o in raw], stream_id="fx_cga")
    if name == "htg":
        return adapt_htg_group(list(iter_htg_rows(raw)), stream_id="fx_htg")
    if name == "asfi":
        return adapt_asfi_podling(raw, stream_id="fx_asfi")
    if name == "dannenberg":
        return adapt_dannenberg_group(raw, stream_id="fx_dannenberg")
    if name == "bitcoin_trust":
        return adapt_bitcoin_trust_network(raw, stream_id="fx_bitcoin")
    if name == "hospital_sepsis":
        return adapt_hospital_sepsis_xes(raw, stream_id="fx_hospital")
    if name == "polycentric_crypto":
        return adapt_polycentric_crypto_crisis(raw, stream_id="fx_polycentric_crypto")
    if name == "bpic15_municipality":
        return adapt_bpic15_municipality_ocel(raw, stream_id="fx_bpic15")
    if name == "servicenow_incident":
        return adapt_servicenow_incident_csv(raw, stream_id="fx_servicenow")
    if name == "bpic13_volvo":
        return adapt_bpic13_volvo_incidents_xes(raw, stream_id="fx_volvo")
    if name == "stackexchange_commons":
        return adapt_stackexchange_knowledge_commons(raw, stream_id="fx_stackexchange")
    if name == "bpic17_loan":
        return adapt_bpic17_loan_underwriting_ocel(raw, stream_id="fx_bpic17")
    if name == "bpic19_p2p":
        return adapt_bpic19_p2p_supply_ocel(raw, stream_id="fx_bpic19")
    raise TheiaRefusal(f"[TELEMETRY-ADAPT-FIXTURE] unknown fixture {name!r}")


def verify_adapter_mini_fixtures() -> dict[str, Any]:
    """Offline certification of all adapters: strict round-trip, text-sentinel exclusion, label quarantine,
    `1/k` mass conservation, observed-field gating, bot stripping and target resolution."""
    fx = build_adapter_mini_fixtures()
    report: dict[str, Any] = {}
    for name in (
        "github", "enron", "eu_core", "wiki_rfa", "cga", "htg", "asfi", "dannenberg",
        "bitcoin_trust", "hospital_sepsis", "polycentric_crypto", "bpic15_municipality",
        "servicenow_incident", "bpic13_volvo", "stackexchange_commons",
        "bpic17_loan", "bpic19_p2p",
    ):
        st = run_adapter_on_fixture(name, fx[name])
        jl = st.to_jsonl()
        theia_check(_TEXT_SENTINEL not in jl, "TELEMETRY-ADAPT-TEXT", f"{name}: raw text crossed the veil")
        h2, ev2 = parse_telemetry_stream_strict(jl)
        theia_check(ev2 == st.events and h2 == st.header, "TELEMETRY-ADAPT-RT", f"{name}: strict round-trip mismatch")
        theia_check(len(st.events) > 0, "TELEMETRY-ADAPT-EMPTY", f"{name}: no events")
        kinds = sorted({e.event_kind for e in st.events})
        report[name] = {"events": len(st.events), "kinds": kinds, "observed": list(st.header.observed_fields),
                        "stats": dict(st.stats)}
    gh = report["github"]
    theia_check("ESCALATE" in gh["kinds"] and "SILENCE_TIMEOUT" in gh["kinds"] and "REVERT_CONTEST" in gh["kinds"]
                and "CONTRIBUTE" in gh["kinds"], "TELEMETRY-ADAPT-GH", f"github kinds {gh['kinds']}")
    theia_check(gh["stats"].get("bot_threads_dropped") == 1 and gh["stats"].get("bot_comments_dropped") == 1,
                "TELEMETRY-ADAPT-BOT", f"bot stripping {gh['stats']}")
    theia_check("recipient_fanout" not in gh["observed"], "TELEMETRY-ADAPT-GATE", "github must not claim fan-out")
    en = run_adapter_on_fixture("enron", fx["enron"])
    msgs = [e for e in en.events if e.event_kind in ("REQUEST", "RESPONSE")]
    mass = sum((e.magnitude_exact for e in msgs), Fraction(0))
    theia_check(mass == Fraction(len({e.channel_id for e in msgs})), "TELEMETRY-ADAPT-MASS", f"1/k mass {mass}")
    theia_check(any(e.recipient_fanout == 4 and e.horizon_order == 1 for e in msgs), "TELEMETRY-ADAPT-CYA",
                "broadcast CC row must be horizon 1")
    theia_check(any(e.event_kind == "RESPONSE" and e.response_latency == 3600 for e in msgs), "TELEMETRY-ADAPT-REPLY",
                "dyadic reply latency")
    theia_check("group_id" not in en.header.observed_fields and "layer_rank" not in en.header.observed_fields,
                "TELEMETRY-ADAPT-GATE", "enron must not claim groups/tiers")
    eu = run_adapter_on_fixture("eu_core", fx["eu_core"])
    theia_check(any(e.horizon_order == 3 for e in eu.events), "TELEMETRY-ADAPT-SILO", "cross-department horizon 3")
    rf = report["wiki_rfa"]
    theia_check(rf["stats"].get("unparsed_dropped") == 1 and rf["stats"].get("ballots") == 4, "TELEMETRY-ADAPT-RFA",
                f"rfa stats {rf['stats']}")
    leaked = False
    try:
        adapt_wiki_rfa([{"SRC": "a", "TGT": "b", "VOT": "1", "YEA": "2005", "DAT": "19:53, 25 January 2005",
                         "RES": "1"}], stream_id="leak")
    except TheiaRefusal:
        leaked = True
    theia_check(leaked, "TELEMETRY-ADAPT-QUAR", "wiki-RfA adapter must refuse RES-bearing records")
    cg = run_adapter_on_fixture("cga", fx["cga"])
    theia_check(cg.stats.get("headers_skipped") == 1 and any(e.horizon_order == 3 for e in cg.events)
                and any(e.event_kind == "RESPONSE" and e.horizon_order == 1 and e.response_latency == 100
                        for e in cg.events), "TELEMETRY-ADAPT-CGA", "cga structure")
    ht = run_adapter_on_fixture("htg", fx["htg"])
    theia_check(ht.header.time_axis == "discrete_round" and ht.stats.get("target_resolution_mismatch", 0) == 0
                and ht.stats.get("antisocial_punishments") == 2
                and any(e.escalation_hops == 1 and e.response_latency == 2 for e in ht.events),
                "TELEMETRY-ADAPT-HTG", f"htg {dict(ht.stats)}")
    lab = htg_label_manifest(list(iter_htg_rows(fx["htg"]["raw"])))
    theia_check(next(iter(lab.values()))["t_rupture"] == 6, "TELEMETRY-ADAPT-HTG-LABEL", f"htg label {lab}")
    asfi_quar = False
    try:
        adapt_asfi_podling({"podling_id": "1", "status": "2", "email_rows": [], "commit_rows": []})
    except TheiaRefusal:
        asfi_quar = True
    theia_check(asfi_quar, "TELEMETRY-ADAPT-ASFI-QUAR", "ASFI adapter must refuse status-bearing records")
    theia_check(
        report["asfi"]["stats"].get("bot_emails_dropped") == 1 and "CONTRIBUTE" in report["asfi"]["kinds"],
        "TELEMETRY-ADAPT-ASFI",
        f"asfi report {report['asfi']}",
    )
    dan_quar = False
    try:
        adapt_dannenberg_group([{"session_id": "S1", "group_id": "G1", "subject_id": "1", "period": 1,
                                 "contributions": [10] * 5, "ostracized": [0] * 5, "collapse_label": True}],
                               stream_id="leak")
    except TheiaRefusal:
        dan_quar = True
    theia_check(dan_quar, "TELEMETRY-ADAPT-DAN-QUAR", "Dannenberg adapter must refuse collapse_label")
    theia_check(
        "DISSENT_VOICE" in report["dannenberg"]["kinds"] and "EXIT" in report["dannenberg"]["kinds"],
        "TELEMETRY-ADAPT-DAN",
        f"dannenberg report {report['dannenberg']}",
    )
    btc_quar = False
    try:
        adapt_bitcoin_trust_network([{"ts": 100, "source": "u1", "target": "u2", "rating": 5, "scam_wave_label": 1}],
                                    stream_id="leak")
    except TheiaRefusal:
        btc_quar = True
    theia_check(btc_quar, "TELEMETRY-ADAPT-BTC-QUAR", "Bitcoin trust adapter must refuse scam_wave_label")
    theia_check(
        report["bitcoin_trust"]["stats"].get("trust_severances") == 1,
        "TELEMETRY-ADAPT-BTC",
        f"bitcoin_trust report {report['bitcoin_trust']}",
    )
    hosp_quar = False
    try:
        adapt_hospital_sepsis_xes(
            [{"case_id": "C_BAD", "events": [(100, "Admission IC", "ward_A")]}],
            stream_id="leak",
        )
    except TheiaRefusal:
        hosp_quar = True
    theia_check(hosp_quar, "TELEMETRY-ADAPT-HOSP-QUAR", "Hospital XES adapter must refuse Admission IC outcome concept")
    theia_check(
        report["hospital_sepsis"]["stats"].get("bundle_3h_breaches") == 1
        and report["hospital_sepsis"]["stats"].get("boarding_stalls") == 1,
        "TELEMETRY-ADAPT-HOSP",
        f"hospital_sepsis report {report['hospital_sepsis']}",
    )
    poly_quar = False
    try:
        adapt_polycentric_crypto_crisis(
            [{"case_id": "CH_BAD", "attack_ts": 100, "return_confirmed": "1", "events": []}],
            stream_id="leak",
        )
    except TheiaRefusal:
        poly_quar = True
    theia_check(poly_quar, "TELEMETRY-ADAPT-POLY-QUAR", "Polycentric crisis adapter must refuse return_confirmed")
    theia_check(
        report["polycentric_crypto"]["stats"].get("confirmed_cross_tier_handoffs") == 1
        and report["polycentric_crypto"]["stats"].get("unacknowledged_broadcasts") == 1,
        "TELEMETRY-ADAPT-POLY",
        f"polycentric_crypto report {report['polycentric_crypto']}",
    )
    bpic_quar = False
    try:
        adapt_bpic15_municipality_ocel(
            [{"case_id": "M1_BAD", "steps": [{"ts": 100, "event_code": "01_BB_630", "resource_id": "r1", "dept_id": "d1"}]}],
            stream_id="leak",
        )
    except TheiaRefusal:
        bpic_quar = True
    theia_check(bpic_quar, "TELEMETRY-ADAPT-BPIC-QUAR", "BPIC15 adapter must refuse 01_BB_ appeal outcome code")
    theia_check(
        report["bpic15_municipality"]["stats"].get("awb45_deficiency_contests") == 1,
        "TELEMETRY-ADAPT-BPIC",
        f"bpic15_municipality report {report['bpic15_municipality']}",
    )
    sn_quar = False
    try:
        adapt_servicenow_incident_csv(
            [{"incident_id": "INC_BAD", "made_sla": "false", "steps": []}],
            stream_id="leak",
        )
    except TheiaRefusal:
        sn_quar = True
    theia_check(sn_quar, "TELEMETRY-ADAPT-SN-QUAR", "ServiceNow adapter must refuse made_sla")
    theia_check(
        report["servicenow_incident"]["stats"].get("parked_wait_user_stalls") == 1
        and report["servicenow_incident"]["stats"].get("pingpong_escalations") == 1,
        "TELEMETRY-ADAPT-SN",
        f"servicenow_incident report {report['servicenow_incident']}",
    )
    v13_quar = False
    try:
        adapt_bpic13_volvo_incidents_xes(
            [{"case_id": "V_BAD", "steps": [{"ts": 100, "concept": "Completed", "transition": "Resolved", "support_group": "g1"}]}],
            stream_id="leak",
        )
    except TheiaRefusal:
        v13_quar = True
    theia_check(v13_quar, "TELEMETRY-ADAPT-BPIC13-QUAR", "Volvo BPIC13 adapter must refuse Completed/Resolved step")
    theia_check(
        report["bpic13_volvo"]["stats"].get("queued_pingpong_bounces") == 1
        and report["bpic13_volvo"]["stats"].get("wait_user_stalls") == 1,
        "TELEMETRY-ADAPT-BPIC13",
        f"bpic13_volvo report {report['bpic13_volvo']}",
    )
    se_quar = False
    try:
        adapt_stackexchange_knowledge_commons(
            [{"ts": 100, "src": "u1", "tgt": "u2", "kind": "a2q", "retained_after_48h": True}],
            stream_id="leak",
        )
    except TheiaRefusal:
        se_quar = True
    theia_check(se_quar, "TELEMETRY-ADAPT-SE-QUAR", "StackExchange adapter must refuse retained_after_48h")
    theia_check(
        report["stackexchange_commons"]["stats"].get("c2q_unanswered_gatekeeping_shunts") == 1
        and report["stackexchange_commons"]["stats"].get("a2q_answers") == 2
        and report["stackexchange_commons"]["stats"].get("c2a_peer_refinements") == 1,
        "TELEMETRY-ADAPT-SE",
        f"stackexchange_commons report {report['stackexchange_commons']}",
    )
    b17_quar = False
    try:
        adapt_bpic17_loan_underwriting_ocel(
            [{"case_id": "A_BAD", "steps": [{"ts": 100, "event_type": "A_Pending"}]}],
            stream_id="leak",
        )
    except TheiaRefusal:
        b17_quar = True
    theia_check(b17_quar, "TELEMETRY-ADAPT-BPIC17-QUAR", "BPIC17 adapter must refuse A_Pending disposition")
    theia_check(
        report["bpic17_loan"]["stats"].get("incomplete_rework_bounces") == 1
        and report["bpic17_loan"]["stats"].get("shotgun_competing_offers") == 1,
        "TELEMETRY-ADAPT-BPIC17",
        f"bpic17_loan report {report['bpic17_loan']}",
    )
    b19_quar = False
    try:
        adapt_bpic19_p2p_supply_ocel(
            [{"case_id": "P_BAD", "steps": [{"ts": 100, "event_type": "Clear Invoice"}]}],
            stream_id="leak",
        )
    except TheiaRefusal:
        b19_quar = True
    theia_check(b19_quar, "TELEMETRY-ADAPT-BPIC19-QUAR", "BPIC19 adapter must refuse Clear Invoice settlement")
    theia_check(
        report["bpic19_p2p"]["stats"].get("maverick_invoices_before_po") == 1
        and report["bpic19_p2p"]["stats"].get("bullwhip_change_reworks") == 1
        and report["bpic19_p2p"]["stats"].get("synchronized_3way_matches") == 1,
        "TELEMETRY-ADAPT-BPIC19",
        f"bpic19_p2p report {report['bpic19_p2p']}",
    )
    return {"version": TELEMETRY_ADAPTERS_VERSION, "ok": True, "fixtures": report}


ADAPTER_REGISTRY: tuple[str, ...] = (
    "github",
    "enron",
    "eu_core",
    "wiki_rfa",
    "cga",
    "htg",
    "asfi",
    "dannenberg",
    "bitcoin_trust",
    "hospital_sepsis",
    "polycentric_crypto",
    "bpic15_municipality",
    "servicenow_incident",
    "bpic13_volvo",
    "stackexchange_commons",
    "bpic17_loan",
    "bpic19_p2p",
)
