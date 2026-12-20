/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Shade.Branch
public import OAI.NumberTheory.RankCircuits.Torque.Shade.Foil

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096


namespace Prism.Rotor

private lemma reindex {S : Type} {m : ℕ} (R : Rail S m) {r} (hr : R.strip.Free r) :
    ∃ σ : Equiv.Perm S, ∀ s, R.index (σ s) = R.pos r s := by
  refine ⟨⟨fun s => R.strip.put s ((twinEquiv _).symm (R.pos r s)),
           fun s => R.strip.put s ((r s).pos.symm (R.index s)), ?_, ?_⟩, ?_⟩
  · intro s
    simp [hr _ _, Rail.pos]
  · intro s
    simp [R.pos_put hr, Rail.index]
  · simp

variable {S : NSA.Obj.{0}} [HIdx S] {m : ℕˢ} {D : Rotor S m} {r : Orders S}
variable {t : ℝˢ}

lemma rotate (hr : hpFree D.strip r) :
    ∃ σ : HPerm S, Fits (zRot σ) (D.paint (natural _)) (D.paint r) := by
  standardize with hr
  obtain ⟨σ,hσ⟩ := reindex _ hr
  refine ⟨σ, ?_⟩
  intro i j h
  simp at h
  subst j
  simp [hσ]

lemma Valid.factor (v : D.Valid t) (w : D.Sized) (hr : hpFree D.strip r) :
    ∃ U N B : zMat S,
      D.encode * U = N ∧ N * B = weight • 1 ∧
      (∀ i j, U i j ≠ 0 → D.paint r j ≤ D.paint (natural _) i) ∧
      (∀ f, D.ordered r f → ∀ i j, N i j ≠ 0 → f j ≤ f i) := by
  have p := v.pos.le
  have k := v.fits w

  standardize with k p hr
  obtain ⟨U,N,B,e,h,l,e'⟩ := Rail.factor _ k hr
  refine ⟨U,N,B,e,e',?_,?_⟩
  · intro i j ne
    simp only [Rail.pos_natural, Function.comp_apply]
    exact spoke_mono _ p (h i j ne)
  · intro f hf i j ne
    exact hf _ _ (l i j ne).1.symm (l i j ne).2

end Prism.Rotor

variable {z : Archive} {s : Slot} {p : HPrime} {m : ℕˢ} {D : Rotor z.Spect m} {t : ℝˢ}

namespace Ink.Shot

variable (h : Shot z s p)
include h

local notation "snap" => lens z s p
local notation "P" => lens z s p (z.main.rampX s)
local notation "hot" => Film z s p


variable {r : Orders z.Spect}

lemma seat_ramp {u : (hot).Aut} {A} (e : u.hom = h.deck.helm.seat A) : u • P = P := by
  apply Flag.Via.fixed
  rw [e]
  exact h.ramp (z.hitch_ok _ _)

lemma seats (v : D.Valid t) (w : D.Sized) (hr : hpFree D.strip r) :
    ∃ (u : (hot).Aut) (A : zMat z.Spect), u.hom = h.deck.helm.seat A ∧
      u • snap (D.sorted z s r) = snap (D.plain z s) ∧
      ∀ f, Printable z.main.G f → D.ordered r f →
        u • h.deck.helm.stripe f = h.deck.helm.stripe f := by
  obtain ⟨U,N,B,e,q,upper,lower⟩ := v.factor w hr
  let u : (hot).Aut := ⟨_,(h.seated q).1⟩
  refine ⟨u,N,rfl,?_,fun f pf hf =>
    Flag.Via.fixed (h.deck.covers.stripe_order pf pf (lower f hf))⟩
  let b := h.deck.helm
  have eq : (h.code v w).hom * b.seat U = u.hom := by
    exact (h.deck.covers.mul trivial trivial).symm.trans (congrArg b.seat e)
  let a : (hot).Aut := ⟨b.seat U, Hom.Bijective.of_comp_inner (eq.symm ▸ u.bijective)⟩
  rw [h.plain v w, show u = h.code v w * a from Iso.hom_injective eq.symm, mul_smul,
    h.sorted v, h.sorted v]
  congr 1
  rw [Flag.smul_eq, Iso.move_add, Iso.move_scale]
  simp only [← Flag.smul_eq,h.seat_ramp (u := a) (A := U) rfl]
  congr 1
  obtain ⟨σ,hσ⟩ := Rotor.rotate hr
  apply Flag.Via.smul_eq (u := a)
    (h.deck.covers.stripe_order (v.ink _) (v.ink _) upper) (b.rot σ).injective
  unfold b
  rw [h.deck.covers.rot_hom]
  exact h.deck.covers.stripe_order (v.ink _) (v.ink _) fun _ _ k => (hσ _ _ k).le

omit h in
lemma mantle_hitch (A : zMat z.Spect) : Mantle (z.hitch p A) := by
  standardize
  exact ⟨fun _ => icast _ A, fun w i j => finEmb_norm_le_one w ⟨_,integral_icast _ A i j⟩,
    fun _ _ _ => rfl, fun _ _ => rfl⟩

lemma seat_lamp [PlaceAPI] (F : Cab z) {q : HParam} (hq : NS q)
    {u : (hot).Aut} {A} (e : u.hom = h.deck.helm.seat A) :
    (u • snap (F.lamp s q)).nd (snap (F.lamp s q)) ≺ 1 := by
  let B := h.hold.boiler F hq
  have m := Bye.mist (f := u) B.loft (by rw [e]; exact B.mantle (mantle_hitch A))
  rw [show B.steam = snap (F.lamp s q) from h.hold.steam F hq] at m
  rtrop only [m]
