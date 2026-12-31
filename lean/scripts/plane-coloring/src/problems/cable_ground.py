"""Ground the cable and trigger constraints between fans."""

import fan_ground as fan
import finite_model


def opposite(v, d):
    return fan.step(v, d), fan.opp(d)


def trigger(session, ends):
    """Cover (vertex, direction) ends and their opposites."""
    ends = tuple(dict.fromkeys(e for src in ends for e in (src, opposite(*src))))

    def add(rule, *domains):
        session.add(
            "OAI.Geometry.PlaneColoring.Pipes.Trigger.Rules." + rule,
            finite_model.Zip(2, ends),
            *domains,
        )

    add("blocked", None)
    add("diff", None)
    add("fires")
    add("active")
    add("opposite")
    add("node")
    return ends


def cable(session, ends):
    """Cover (vertex, direction) ends and their opposites."""
    ends = trigger(session, ends)
    prefix = "OAI.Geometry.PlaneColoring.Pipes.Cable.Rules."
    session.add(prefix + "mark", tuple(dict.fromkeys(v for v, _ in ends)), fan.C)

    def add(rule, *domains):
        session.add(prefix + rule, finite_model.Zip(2, ends), *domains)

    add("pale", fan.C)
    add("recv", fan.PAIR)
    add("recv_pair", None)
    add("ice")
    add("tooth", None)
    add("swap", None)
    add("gift")
    add("hot", None)
    return ends
