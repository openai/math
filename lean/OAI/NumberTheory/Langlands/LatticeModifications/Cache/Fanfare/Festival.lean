module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sweet.Gaiety
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Concert

/-! # Consequences at a valid perch -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}

structure Festive (h : Perch x U F G m) : Prop where
  X : h.ex.Sweet U F m
  Y : h.ey.Sweet U G m
  le : baseX h ≤ baseY h

lemma festive {p : x.Buttons} {s : ℕ → ℕ} (k : h.ValidAt p s) : Festive h := by
  obtain ⟨_, a⟩ := k.gx
  obtain ⟨_, b⟩ := k.gy
  exact ⟨a.sweet, b.sweet, (U.cls_le _ _).mpr (k.layout.mono fun _ d => d.seed_le)⟩

section

open Shuttle

omit [Serre.Available.{0}] in
private lemma intake_aux {N : Machine I} {H : Hedge N} {v : Viewer N}
    {C D : Type} [Category C] [Category D] (f : Raw H v ⥤ C) (g : C ⥤ D)
    (x : H.grove.graph.Rep D) (k : Nonempty ((caught H v).post (f ⋙ g) ≅ x)) :
    ∃ i : ∀ a, g.obj (f.obj a) ≅ x.obj (Shuttle.index a),
    ∀ {a b : Raw H v} (e : H.Arrow a.grain b.grain),
      g.map (f.map (catchEdge a b e)) ≫ (i b).hom =
        (i a).hom ≫ @x.map (Shuttle.index a) (Shuttle.index b) e := by
  obtain ⟨l⟩ := k
  exact ⟨fun a => Graph.Rep.isoAt l (Shuttle.index a),
    fun {a b} e => l.hom.naturality (i := Shuttle.index a) (j := Shuttle.index b) e⟩

end

namespace Festive

open Shuttle

variable [TicketLaw] (k : Festive h)
include k

lemma reads : Reads h := by
  obtain ⟨_, d⟩ := k.X.gift
  exact d.read

lemma intake : Nonempty (Intake h) := by
  obtain ⟨i,e⟩ := intake_aux (cpx.ι _) h.j.h _ k.reads
  exact ⟨⟨i,@e⟩⟩

lemma hinged : Hinged h.hedgeX (x.viewer m) := by
  obtain ⟨_, d⟩ := k.X.gift
  exact d.hinged

lemma whole {z} (hz : z ∈ F.cone.tube) : Whole (h.vX.P.price z) h.j := by
  obtain ⟨_, d⟩ := k.X.gift
  exact d.whole hz

lemma stile [Years.SummerLaw] : Stile h :=
  ⟨k.X.high, k.Y.high, k.le, k.reads⟩

end Festive

variable [Years.SummerLaw]

lemma springX (k : h.ex.Sweet U F m) :
    AwardX (h := h) k.watts (k.actor .direct) :=
  ⟨_, _, _, k.lights .direct⟩

lemma springY (k : h.ex.Sweet U F m) (l : h.ey.Sweet U G m) :
    AwardY (h := h) k.watts (l.actor .direct) :=
  ⟨_, _, _, l.lights .direct⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
