module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Offset
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Ascent

/-!
# Floatwheel: pay as you go
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission Probe _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F G : Face} {a : ℚ} {m n : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t : Torches x p} {d : Deck U}

def colorless (w : Qty) : Fee := ⟨w,0⟩

lemma colorless_live {w : Qty} (h : F.White w) (ha : 0 < a) :
    (colorless w).Live F a :=
  ⟨h, le_rfl, mul_nonneg ha.le (Finset.sum_nonneg (fun i _ => h.nonneg i))⟩

namespace Torches

lemma Funds.backs_colorless {w : Qty} (g : t.Funds U F a m b s d)
    (peer : (t.duo F a m).Peer (m.station U F) (head F a))
    (h : F.White w) :
    (x.axis b s m w).Backs (colorless w).pace (t.decree U F a m) :=
  g.bare_backs peer (colorless_live h g.lit.pos)

lemma white_unary {w : Qty} (h : F.Sunray w) (u : ∃ r, F.slots = {r}) :
    F.White w := by
  obtain ⟨r,e⟩ := u
  refine ⟨h.supports, h.nonneg, ?_⟩
  obtain ⟨i, hi⟩ := h.nonempty
  have ei : i ∈ F.slots := Qty.lit_subset h.supports hi
  simp only [e, Finset.mem_singleton] at ei ⊢
  rintro j rfl
  exact ei ▸ (Qty.mem_lit h.supports _).mp hi

variable {σ : Type} {L : Daylot σ}

lemma Funds.backs_spokes (g : t.Funds U F a m b s d)
    (peer : (t.duo F a m).Peer (m.station U F) (head F a))
    (v : L.Ok F s) (i : σ) :
    (x.spokes b m L i).Backs (dial (colorless ∘ L.ray) i) (t.decree U F a m) := by
  rw [Years.spokes_eq v]
  exact g.backs_colorless peer (white_unary (v.sun i) g.lit.unary)

section
variable [Countable σ]

lemma Funds.fuse (g : t.Funds U F a m b s d)
    (peer : (t.duo F a m).Peer (m.station U F) (head F a))
    (v : L.Ok F s) :
    ∃ z : x.Floatwheel b m L, z.Ready U F ∧ t.Paid U F a (colorless ∘ L.ray) z :=
  (g.age.works v).same (g.backs_spokes peer v) g.age.basic rfl

variable [Serre.Available.{0}] [Service]

lemma Backed.fuse (g : t.Backed U F a m b s) (v : L.Ok F s) :
    ∃ z : x.Floatwheel b m L, z.Ready U F ∧ t.Paid U F a (colorless ∘ L.ray) z :=
  g.choose_spec.fuse g.life.peer v

lemma Backed.fuse_shift {r : ℝ}
    (g : t.Backed U G a n b s) (h : x.Age U b s d F m)
    (e : Theme.Records.Augment U F m G n r) (v : L.Ok F s) :
    ∃ z : x.Floatwheel b m L, z.Ready U F ∧ t.Paid U G a (colorless ∘ L.ray) (z.shift n) :=
  (h.works v).pair (M := x.machine m) (R := (x.machine n).R) (q := Years.colors x b m L n)
    (θ' := dial (colorless ∘ L.ray)) (f := Forge.pastels _ _)
    (e' := t.decree U G a n) h.basic (g.choose_spec.backs_spokes g.life.peer (v.mono e.face))
    (h.paints g.choose_spec.age e)

end

variable [Serre.Available.{0}] [Finite σ]
    {r : ℝ} {h : (x.stage U).Includes F m G n}
    {z : x.Floatwheel b n L} {c : Stamp (x.machine n)}

lemma Paid.included_valid [Forge.DialLaw]
    (ok : t.Paid U G a (colorless ∘ L.ray) z)
    (g : t.Backed U G a n b s)
    (pl : (Abacus.mk c z.ruler).Placed ((x.stage U).bill G n) r (h.seeds _)) :
    (paid (colorless ∘ L.ray) z c).Valid (t.bill U G a n)
      (Fee.stencil G (colorless ∘ L.ray)) r (h.seeds _) :=
  ⟨⟨pl.pos,pl.scaled,pl.packet,fun v => pl.seed (v.1,0)⟩, ok.calibrated g⟩

lemma Paid.included_offset_valid [Forge.WheelLaw] [GridLaw]
    (ok : t.Paid U G a (colorless ∘ L.ray) z)
    (g : t.Backed U G a n b s)
    (pl : (Abacus.mk c z.ruler).Placed ((x.stage U).bill G n) r (h.seeds _))
    (y : ℚ) :
    (offset y (colorless ∘ L.ray) z c).Valid (t.bill U G a n)
      (Fee.shifted G y (colorless ∘ L.ray)) r (h.seeds _) :=
  ⟨⟨pl.pos,pl.scaled,pl.packet,fun v => pl.seed (v.1,0)⟩, ok.offset_calibrated g y⟩

end Torches
end OAI.NumberTheory.Langlands.LatticeModifications.XP
