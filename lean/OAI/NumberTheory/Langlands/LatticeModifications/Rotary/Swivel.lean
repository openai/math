module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Hinge.Rotor
public import OAI.NumberTheory.Langlands.LatticeModifications.Finery

/-! Rotation PD at fixed key level. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space uBranch
open scoped Stroke

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

section
variable {σ : E ≃ E} {w : List (Step n E)} {X : Space k}

variable [BM (Space k)] [Biv (Space k)] {L M : Space k} (q : BRep X.toPt) (x : Op X.toPt)

def tie (q : BRep X.toPt) (x : Op X.toPt) (L : Space k) : Stroke L (X ×ₛ L) :=
  (Stroke.mk _ q x).base (prod.isPullback ..)

lemma knot (o : Stroke L M) : o ⨟ tie q x M = tie q x L ⨟ o.east X :=
  (((Stroke.mk _ q x).copy (prod.isPullback ..)).factor (u' := o.f) (v' := (o.east X).f)
    ((Stroke.mk _ q x).copy (prod.isPullback ..)) rfl rfl rfl).swap (o.east_copy X)

variable [Finite E] {t l u : ℕ} {f : X ⟶ marked p k σ w}
    [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
    [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]

def packet (S : Scaffold t l f u) (q : BRep X.toPt) (x : Op X.toPt) :
    Stroke (uAtlas p k σ w l) (over t l f) :=
  ⟨project .., Op.poincare_rep (returnLeg.strong_orient ..)
    (MarkerOrientationLaws.calibrated S.r S.bound) q, pd _ _ _ x⟩

omit [Finite E] in
lemma pd_rule (S : Scaffold t l f u) :
    hoist p k σ w l ⨟ packet S q x = tie q x _ ⨟ S.D :=
  Stroke.ext rfl (Op.poincare_rule (returnLeg.strong_orient ..)
    (MarkerOrientationLaws.calibrated S.r S.bound) q x)

variable [JetHomotopy p k n E] [LoftLaw p k n E]

lemma Cabin.pd {S : Scaffold t l f u} {d : X ⟶ M}
    {o : Stroke (latSpace p k n E) M} {a : (isoJet.gd p k n E l).Action o.f}
    (c : Cabin S d o a) (r : Stroke M (uAtlas p k σ w l)) (s : ℚ)
    (e : o ⨟ r = s • hoist p k σ w l)
    (g : pb.snd .. ≫ project .. ≫ r.f = c.post ≫ a.gd.src) :
    r ⨟ packet S q x ⨟ S.J = s • (tie q x M ⨟ c.ascent ⨟ S.R) := by
  refine c.strong.cancel ?_ ?_
  · change pb.snd .. ≫ project .. ≫ _ = S.front ≫ c.step ≫ prod.snd
    rw [g, ← Category.assoc,c.step_front]
    rfl
  · rw [← Stroke.assoc,e, Stroke.smul_next,Stroke.next_smul,
        ← Stroke.assoc (hoist ..),pd_rule,Stroke.assoc,S.stable,
        ← Stroke.assoc o,knot,Stroke.assoc,
        ← Stroke.assoc (o.east _),c.lift_eq]
end

section
variable [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
    [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
    [Finite E] [JetHomotopy p k n E] [JetAcyclic p k n E] [LoftLaw p k n E]

variable {v : List (Step n E)} {t l m b : ℕ} {σ : E ≃ E} {u : List (Step n E)}
    {X : Space k}
    {f : X ⟶ marked p k σ (u++v)} {g : X ⟶ marked p k σ (roll σ u v)}

namespace Hinge

variable (h : Hinge t l m b f g)
variable (q : BRep X.toPt) (x : Op X.toPt)

lemma pd (hp : Pace p k n E) :
    (packet h.T q x).base h.cart =
      ((p : ℚ) ^ wordDim v) • packet h.S q x := by
  let delta := (h.r.crank σ u).base h.cart.flip
  have back := (h.r.crank σ u).copy h.cart.flip
  change (h.r.crank σ u).Copy _ _ delta at back
  have rise : delta.Copy h.T.J.f h.S.J.f h.hop :=
    (((h.r.key.copy (h.r.square σ u))).trans back).factor h.copy_hop rfl rfl rfl
  have joist : h.T.J.Copy delta.f h.hop.f h.S.J := h.S.copied_J h.T h.turn rfl
  apply h.S.J_univ.cancel
  · rfl
  suffices h.r.highRod σ u ⨟ (packet h.T q x).base h.cart ⨟ h.S.J =
      h.r.highRod σ u ⨟ (((p : ℚ) ^ wordDim v) • packet h.S q x) ⨟ h.S.J by
    apply (hoist_strong p k σ (u++v) l).cancel
    · rfl
    rw [← h.r.retreat_highRod,Stroke.assoc,Stroke.assoc (retreat ..),this]

  have lo := h.low.pd q x _ _ (h.r.march_lowRod σ u hp) rfl
  have hi := h.high.pd q x (h.r.highRod σ u) 1
    ((h.r.retreat_highRod σ u).trans (one_smul _ _).symm) rfl
  rw [one_smul] at hi
  have switch := ((packet h.T q x).copy h.cart).swap (c := h.r.crank σ u) (c' := delta) back
  rw [Stroke.smul_next,Stroke.next_smul,hi,
    ← h.r.turnRod,Stroke.assoc,← Stroke.assoc (h.r.crank ..),
    switch, Stroke.assoc,joist.swap rise,
    ← Stroke.assoc _ h.T.J,← Stroke.assoc,lo,
    Stroke.smul_next,Stroke.assoc,h.ascent_hop]

end Hinge
end

variable (p k n E) [Finite E]
variable [ChowBM k] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
    [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
    [JetHomotopy p k n E] [JetAcyclic p k n E] [LoftLaw p k n E]

theorem swivel (hp : Pace p k n E) : Swivel p k n E where
  turn := by
    intro σ u v X f g a b t l m r hf r' hg e h hx x
    have rm := r'.path.trans r'.le
    simp only [List.length_append,List.length_map] at rm
    have z : Ratchet p k v l m :=
      ⟨h,by
        change (v.length : ℕ∞) + v.length ≤ m
        rw [← Nat.cast_add]
        exact (Nat.cast_le.mpr (by omega)).trans rm,
        Nat.cast_pos.mp (r'.pos.trans_le r'.le)⟩
    let P : Hinge t l m (l+l) f g :=
      ⟨z, ⟨_,r,hf,le_rfl⟩,⟨_,r',hg,
        add_le_add (Nat.cast_le.mp h.le) (Nat.cast_le.mp h.le)⟩, e⟩
    exact Stroke.mk_inj (P.pd hx x hp)

end OAI.NumberTheory.Langlands.LatticeModifications.Rotary
