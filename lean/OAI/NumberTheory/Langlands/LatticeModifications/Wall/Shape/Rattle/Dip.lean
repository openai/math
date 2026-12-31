module

public import OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode.Hue
public import OAI.NumberTheory.Langlands.LatticeModifications.Pitched
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tone
import OAI.NumberTheory.Langlands.LatticeModifications.HueFull
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# Dipping the core

`Dip` asserts a local coefficient law in a hot comparison, normalized
by the proposed monomial in t,u,v. More precisely: the block determinant
(`bead`, given by cleared path transport) factors modulo the tag as the
monomial times a unit; `Dip` tracks the residue of this unit, to be used
where t vanishes.

This file also constructs such coefficients for full-level joined
matrices over a pitched chart (center principal with given generator u,
t=u*v). Coefficients at lower levels can simply use higher ones.
Compatibility for arrows at finite level: see DipCompat.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

open AG CategoryTheory JetRing
open Profile Exchange

variable {R : Roster} {S : Shape R} (r : S.Rattle)
  {i : R.I} {a : TipData R.n R.E} {l : ℕ∞} {A B : R.Alg}

local notation "τ" => WittVector.teichmuller R.p

def Dip (h : (r.tip i).info = some a) (p : 1 ≤ l) (m : a.Mode) (t u v : R.Coord A)
    (q : S.inputs A) (x : S.atlas l A) (y : r.dst.atlas l A) (z : A) : Prop :=
  ∃ w, m.Hue (r.square h x y) (S.tags l q (r.left h)) (S.tags l q (r.right h))
      (of (τ (m.dye t u v))) w ∧
    core.proj R.p A (residue (zero_lt_one.trans_le p) w) = z

variable {r} {h : (r.tip i).info = some a} {p : 1 ≤ l} {m : a.Mode}
  {t u v : R.Coord A} {q : S.inputs A} {x : S.atlas l A} {y : r.dst.atlas l A} {z : A}

lemma Dip.map (d : r.Dip h p m t u v q x y z) (f : A ⟶ B) :
    r.Dip h p m (core.map R.p f t) (core.map R.p f u) (core.map R.p f v)
      (S.inputs.map f q) ((S.atlas _).map f x) ((r.dst.atlas _).map f y) (f z) := by
  obtain ⟨w,k,rfl⟩ := d
  refine ⟨R.jetMap l f w, ?_, ?_⟩
  · rw [square_map]
    have kf := k.map (R.jetMap _ f)
    rw [tags,tags,R.map_tag,R.map_tag] at kf
    rw [Ground.jetMap,map_of,WittVector.map_teichmuller,← m.dye_map] at kf
    exact kf
  · rw [Ground.jetMap,residue_map]
    exact congrArg (fun g : R.Coord A ⟶ B =>
      g (residue (zero_lt_one.trans_le p) w)) (core.map_proj R.p f)

lemma Dip.forget (d : r.Dip h p m t u v q x y z)
    {k : ℕ∞} (pk : 1 ≤ k) (le : k ≤ l) :
    r.Dip h pk m t u v q ((S.forget le).app x) ((r.dst.forget le).app y) z := by
  obtain ⟨w,d,rfl⟩ := d
  refine ⟨lower le w, ?_, by rw [residue_lower]⟩
  rw [square_forget]
  have dl := d.map (lower le)
  rw [tags,tags,R.lower_tag,R.lower_tag,lower_of] at dl
  exact dl

lemma Dip.congr (d : r.Dip h p m t u v q x y z) {q' : S.inputs A}
    (L : q (r.left h) = q' (r.left h)) (R' : q (r.right h) = q' (r.right h)) :
    r.Dip h p m t u v q' x y z := by

  simpa only [Dip,tags,L,R'] using d

lemma panel_tag (m : a.Mode) (h : (r.tip i).info = some a) (l) (q : S.inputs A) :
    m.pick (S.tags l q (r.left h)) (S.tags l q (r.right h)) = S.tags l q (m.panel h) := by
  rw [m.panel_eq,m.pick_map]

lemma panel_res_zero (p : 1 ≤ l) (zero : core.proj R.p A (q (m.panel h)) = 0) :
    core.proj R.p A (residue (zero_lt_one.trans_le p)
      (m.pick (S.tags l q (r.left h)) (S.tags l q (r.right h)))) = 0 := by
  rw [panel_tag,tags,Ground.tag,residue_of,← WittVector.constantCoeff_apply,
    map_sub,map_natCast,ZeroCast.eq_zero,WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero]
  simp only [map_sub,map_zero,zero,sub_self]

lemma Dip.special (d : r.Dip h p m t u v q x y z)
    (zero : core.proj R.p A (q (m.panel h)) = 0) :
    core.proj R.p A (residue (zero_lt_one.trans_le p)
      (m.bead (r.square h x y) (S.tags l q (r.left h)) (S.tags l q (r.right h)))) =
      core.proj R.p A (m.dye t u v) * z ∧ IsUnit z := by
  obtain ⟨w,k,rfl⟩ := d
  have e := k.special ((core.proj R.p A).hom.toRingHom.comp
    (residue (zero_lt_one.trans_le p))) (panel_res_zero p zero)
  simp only [RingHom.comp_apply,residue_of,WittVector.teichmuller_coeff_zero] at e
  exact e

section
variable {p₀ n : ℕ} [Fact p₀.Prime] {E C : Type}
  [CommRing C] [ZeroCast C p₀] [PerfectRing C p₀]
  {a₀ : TipData n E} {T : Tile p₀ C} {u₀ v₀ : C}

private lemma top_hue (m₀ : a₀.Mode) (good : T.Good)
    {d : Square n E (JetRing p₀ ⊤ C)} (hd : d.Valid a₀.x a₀.y (of T.γ) (of T.α))
    (ht : T.t = u₀*v₀)
    (cen : center a₀.x a₀.y T.t (Gauge.map (residue (by simp)) d.g) = Ideal.span {u₀}) :
    ∃ w, m₀.Hue d (of T.γ) (of T.α)
      (of (WittVector.teichmuller p₀ (m₀.dye T.t u₀ v₀))) w := by
  obtain ⟨d',rfl⟩ : ∃ d' : Square n E (WittVector p₀ C), d'.map of = d :=
    ⟨d.map (topEquiv (p := p₀) (R := C)).symm.toRingHom, congrArg d.map
      (show of.comp topEquiv.symm.toRingHom = RingHom.id _ from
        RingHom.ext topEquiv.apply_symm_apply)⟩
  have hd' := (Square.valid_map_iff topEquiv.injective).mp hd
  have e : Gauge.map (residue (show (0 : ℕ∞) < ⊤ by simp)) (d'.map of).g =
      Gauge.map WittVector.constantCoeff d'.g :=
    congrArg (fun φ => Gauge.map φ d'.g)
      (show (residue (show (0 : ℕ∞) < ⊤ by simp)).comp of = WittVector.constantCoeff from
        RingHom.ext (residue_of (by simp)))
  rw [e] at cen

  obtain ⟨w,k⟩ := m₀.exists_hue good hd' ⟨ht,cen⟩
  exact ⟨_,k.map of⟩

end

lemma exists_dip (m : a.Mode) (hp : r.Pitched h q t)
    {x : S.atlas ⊤ A} {y : r.dst.atlas ⊤ A}
    (j : r.Joins q x y) (ht : t = u*v)
    (cen : r.coreIdeal h (by simp) t x = Ideal.span {u}) :
    ∃ z, r.Dip h le_top m t u v q x y z := by
  obtain ⟨T,rfl,good,L,R'⟩ := hp.tile R.p
  have L' : of T.γ = S.tags ⊤ q (r.left h) := by rw [L]; rfl
  have R'' : of T.α = S.tags ⊤ q (r.right h) := by rw [R']; rfl
  obtain ⟨w,k⟩ := top_hue m good (d := r.square h x y)
    (by rw [L',R'']; exact j.valid h) ht cen
  rw [L',R''] at k
  exact ⟨_,w,k,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
