module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Palette
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTopology
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint

/-! The connected monodromy upper bound via finite orbit. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
open Groups Curves Matrix

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : V.Pan n} {Y : V.Pan m} {w u : ℤ} {B : Matrix n n ℂ} {D : Matrix m m ℂ}

section Orbit

variable (e : TensorExpr) (v : e.idx n → ℂ) {G : Subgroup (GL n ℂ)}

private abbrev move (g : GL n ℂ) :=
  (e.eval g).val *ᵥ v

private lemma move_mul (g h : GL n ℂ) :
    move e v (g * h) = move e (move e v h) g := by
  simp only [move, map_mul, Units.val_mul, mulVec_mulVec]



open Set

private lemma regular_move : Regular (move e v) :=
  e.regular_eval.units_val.matrix_mulVec regular_const


private lemma finite_move (h : ∀ g ∈ zIdentityComponent G, move e v g = v) :
    ((move e v) '' G).Finite := by
  let H := (zIdentityComponent G).subgroupOf G
  have : H.FiniteIndex := ⟨zIdentityComponent_relIndex_ne_zero G⟩
  refine (finite_range (fun x : G ⧸ H => move e v x.out)).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  refine ⟨QuotientGroup.mk (⟨g,hg⟩ : G), ?_⟩
  obtain ⟨t,ht⟩ := QuotientGroup.mk_out_eq_mul (s := H) (⟨g,hg⟩ : G)
  beta_reduce
  rw [ht, Subgroup.coe_mul, move_mul, h t.val.val t.prop]


private lemma fixed_move (hf : ((move e v) '' G).Finite)
    {g} (hg : g ∈ zIdentityComponent (zSubgroupClosure (G : Set (GL n ℂ)))) :
    move e v g = v := by
  have hi := (zIrreducible_zIdentityComponent
    (zSubgroupClosure (G : Set (GL n ℂ)))).image (regular_move e v)
  have := hf.to_subtype
  obtain ⟨x,hx⟩ := hi.subset_iUnion
    (fun i : (move e v) '' G => zClosed_of_finite (finite_singleton i.val)) (by
      rintro _ ⟨t,ht,rfl⟩
      have : move e v t ∈ (move e v) '' G :=
        zClosure_minimal (subset_preimage_image _ _) ((zClosed_of_finite hf).preimage (regular_move e v))
          (mem_zSubgroupClosure.mp (zIdentityComponent_le _ ht))
      exact mem_iUnion.mpr ⟨⟨_,this⟩,rfl⟩)
  have : v = x.val := hx ⟨1, Subgroup.one_mem _, by simp [move]⟩
  exact (show move e v g = x.val from hx ⟨g,hg,rfl⟩).trans this.symm

end Orbit


def envelope (X : V.Pan n) (p : Nat.Primes) : Subgroup (GL n ℂ) :=
  zSubgroupClosure (Set.range (fun g => X.T (.et p g)))

lemma closed_envelope (X : V.Pan n) (p : Nat.Primes) :
    ZClosed (envelope X p : Set (GL n ℂ)) := zClosed_zSubgroupClosure _

variable (p : Nat.Primes)

open Arith.Local Set

attribute [local instance] vpFact

lemma ContinuousEt.zclosed (hc : ContinuousEt X)
    {S : Set (GL n ℂ)} (h : ZClosed S) : IsClosed {g | X.T (.et p g) ∈ S} := by
  obtain ⟨ρ,hr,hρ⟩ := hc p
  simp_rw [← hρ]
  have hct : @Continuous (GL n ℚ_[p]) (GL n ℂ) _ (zariski _)
      (GeneralLinearGroup.map (stdEmb p)) :=
    Embedded.continuous _ (Embedded.regular_gl _ continuous_id)
  let := zariski (GL n ℂ)
  exact h.isClosed.preimage (hct.comp hr)


variable {R : Type} [CommRing R] {s : R →+* ℂ}
variable {x : DOpen f} {γ : πpath a x}
variable {d : GalAt s → V.Γ}

lemma mono_le_envelope : Mono (specialize X γ d) p ≤ envelope X p :=
  zSubgroupClosure_mono (by rintro _ ⟨g,rfl⟩; exact ⟨d g, rfl⟩)


lemma ContinuousEt.mono_eq (hc : ContinuousEt X) (hd : DenseRange d) :
    Mono (specialize X γ d) p = envelope X p := by
  refine le_antisymm (mono_le_envelope p)
    (zSubgroupClosure_minimal (range_subset_iff.mpr ?_) (zClosed_zSubgroupClosure _))
  exact fun g => hd.induction_on g (hc.zclosed p (zClosed_zSubgroupClosure _))
    (fun g => subset_zSubgroupClosure _ ⟨g,rfl⟩)


lemma mt_specialize :
    (specialize X γ d).mt LI.hod = hue X ⟨x,γ⟩ := rfl

lemma hue_le (h : Compared (specialize X γ d)) :
    hue X ⟨x,γ⟩ ≤ zIdentityComponent (envelope X p) := by
  rw [← mt_specialize (d := d), h p]
  exact zIdentityComponent_mono (mono_le_envelope p)


/-- Generation by the chosen decomposition group and geometric loops. -/
def Generates (d : GalAt s → V.Γ) : Prop :=
  ∀ g, ∃ σ, (d σ)⁻¹ * g ∈ closure (range V.loop)

variable {e : TensorExpr} {v : e.idx n → ℂ}

private lemma loop_eq (δ : πpath a a) :
    move e v (wheel X p δ) = (wheel (X.eval e) p δ).val *ᵥ v := by
  simp only [wheel, RSys.eval_T, move]


private lemma Tracks.fixed_move (k : Tracks (X.eval e) v) (hc : ContinuousEt X)
    (ht : Compared (specialize X γ d)) (hg : Generates d) {g}
    (h : g ∈ zIdentityComponent (envelope X p)) :
    move e v g = v := by
  let ρ := MonoidHom.mk' (fun g => X.T (.et p g)) (hc.mul p)
  refine View.fixed_move e v (G := ρ.range) ?_ h
  let O := range (fun δ => (wheel (X.eval e) p δ).val *ᵥ v)
  have f : O.Finite := k.finite p
  let G := Mono (specialize X γ d) p
  have he := ((mt_specialize (γ := γ)).symm.trans (ht p))
  refine (f.biUnion (t := fun u => move e u '' G) ?_).subset ?_
  · rintro _ ⟨δ,rfl⟩
    exact finite_move _ _ fun _ hg =>
      (k.turn p δ ⟨_,γ⟩).fixed (by rw [he]; exact hg)
  · rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    obtain ⟨σ,hσ⟩ := hg y
    have ho : move e v (ρ ((d σ)⁻¹ * y)) ∈ O := by
      refine closure_minimal ?_
        (hc.zclosed p ((zClosed_of_finite f).preimage (regular_move e v))) hσ
      rintro _ ⟨δ,rfl⟩
      exact ⟨δ,(loop_eq p δ).symm⟩
    exact mem_biUnion ho ⟨ρ (d σ), subset_zSubgroupClosure _ ⟨σ,rfl⟩, by
      rw [← move_mul, ← map_mul, mul_inv_cancel_left]⟩


lemma Mosaic.envelope_eq [Chevalley] (k : Mosaic X) (ht : Compared (specialize X γ d))
    (hg : Generates d) {S : Set (Route a)} (s : Sample X S)
    (hs : ∀ b ∈ S, hue X b ≤ zIdentityComponent (envelope X p)) :
    zIdentityComponent (envelope X p) = palette X univ := by
  rw [← s.full k]
  refine le_antisymm ?_ (palette_le (closed_envelope X p).zIdentityComponent hs)
  obtain ⟨e,v,hv,he⟩ := s.vector k
  exact fun _ h => (he _).mpr (hv.fixed_move p k.et ht hg h)

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
