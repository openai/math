module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Recovery
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.CrossMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Stable invariance under folds

A score-preserving algebra map acting like a movement on some column
doesn't change the stable vector. Test independent-column cross product
with a fresh sub-column.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow Meter Forms Pairing CategoryTheory
open scoped InnerProductSpace

namespace Shadow.Pool

open Cardinal

lemma spare {W : Type} {P : Pool W} (p q : P.Move) (I : Finset P.I) :
    ∃ c a b : P.Move, (∀ i j, a i ≠ (p*c) j) ∧ (∀ i j, b i ≠ (q*c) j) ∧
      (∀ i ∈ I, a i = i) ∧ (∀ i ∈ I, b i = i) := by
  let X : Set P.I := (p ⁻¹' I) ∪ (q ⁻¹' I)
  have hx : X.Finite := (I.finite_toSet.preimage p.injective.injOn).union
    (I.finite_toSet.preimage q.injective.injOn)
  have := hx.countable.to_subtype
  obtain ⟨u,hu⟩ := Place.exists_avoiding P.wire P.wire P.aleph0_le P.size
    (fun t => (P.fiber t).ge) X
    (mk_le_aleph0.trans_lt (aleph0_lt_continuum.trans P.large))
  have aux (r : P.Move) (hr : ∀ i, r i ∈ I → i ∈ X) :
      ∃ a : P.Move, (∀ i j, a i ≠ (r*(u*P.fork.l)) j) ∧ ∀ i ∈ I, a i = i := by
    let incl : Place (fun i : I => P.wire i) P.wire := ⟨⟨_,Subtype.val_injective⟩,fun _ => rfl⟩
    obtain ⟨a,ha,he⟩ := Place.extend_of_disjoint (s := ↑I) incl (r*(u*P.fork.r))
      (fun i j h => hu _ (hr _ (h ▸ (show incl i ∈ I from i.property))))
    refine ⟨a,fun i j h => ?_,fun i hi => ha ⟨_,hi⟩⟩
    by_cases hi : i ∈ I
    · rw [show a i = i from ha ⟨_,hi⟩] at h
      exact hu _ (hr _ (h ▸ hi))
    · rw [he i hi] at h
      exact P.fork.apart j i (u.injective (r.injective h.symm))
  obtain ⟨a,ha,ha'⟩ := aux p (fun _ => Or.inl)
  obtain ⟨b,hb,hb'⟩ := aux q (fun _ => Or.inr)
  exact ⟨_,_,_,ha,hb,ha',hb'⟩

end Shadow.Pool

namespace Scores

variable {k W : Type} [Field k] [Points k] [Points.HeightAPI k]
  {G : Ground} {A : Arena G} {P : Pool W} {d : Model k P} {s : Scores A d.R}
  [s.Play d] [(s.meter k).Regular] [(s.meter k).Carries (s.meter k).height]

local notation "m" => s.meter k

variable {R S : CommAlgCat.{0} k} {ρ : R →ₐ[k] d.R}
  {f : d.R →ₐ[k] d.R}

lemma v_invariant_two (h : (m).Through (m) 1 f) (hr : (m).Rational ρ)
    (a b p q : P.Move) (ha : ∀ i j, a i ≠ p j) (hb : ∀ i j, b i ≠ q j)
    (he : ∀ x, f (d.move a (ρ x)) = d.move b (f (ρ x)))
    (hp : ∀ x, f (d.move p x) = d.move q x) (x : Phi R) :
    (m).v d (f.comp ρ) x = (m).v d ρ x := by
  have := s.hasSt
  have hc := s.meter_compatible
  have hr' : (m).Rational (f.comp ρ) := fun z => h.rat (hr z)
  have aux (σ : R →ₐ[k] d.R) (hs : (m).Rational σ) :
      (⟪(m).v d (f.comp ρ) x,(m).v d σ x⟫_ℂ).re =
        (⟪(m).v d ρ x,(m).v d σ x⟫_ℂ).re := by
    obtain ⟨c,hl,hq⟩ := P.fork.factors ha
    let τ := (d.move c).comp (pair d ρ σ)
    have ht : (m).Rational τ := hc.rat_move (hc.rat_pair hr hs) c
    have ht' : (m).Rational (f.comp τ) := fun z => h.rat (ht z)
    have h₁ z : τ (left R R z) = d.move a (ρ z) := by
      rw [AlgHom.comp_apply,pair_left,← d.move_mul,hl]
    have h₂ z : τ (right R R z) = d.move p (σ z) := by
      rw [AlgHom.comp_apply,pair_right,← d.move_mul,hq]
    rw [hr.v_inner d hs ht _ _ _ _ ha h₁ h₂,
      hr'.v_inner d hs ht' (left R R) (right R R) _ _ hb
        (fun z => (congrArg f (h₁ z)).trans (he z))
        (fun z => (congrArg f (h₂ z)).trans (hp _)), h.bil ht (fun _ => rfl), one_mul]
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [inner_sub_right, inner_sub_left, inner_sub_left]
  simp only [RCLike.re_to_complex]
  rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, aux _ hr', aux _ hr]
  ring

public lemma v_invariant [Points.AccessAPI k]
    (h : (m).Through (m) 1 f) (p q : P.Move) (he : ∀ x, f (d.move p x) = d.move q x)
    (hr : (m).Rational ρ) (x : Phi R) :
    (m).v d (f.comp ρ) x = (m).v d ρ x := by
  classical
  obtain ⟨U,hU,hu⟩ := Phi.finite_supp x
  let X := ρ '' U ∪ f.comp ρ '' U
  have hX := (hU.image ρ).union (hU.image (f.comp ρ))
  choose j hj using d.cover
  let I := hX.toFinset.biUnion j
  have hI {x} (hx : x ∈ X) : x ∈ d.onWord I :=
    d.mono (Finset.subset_biUnion_of_mem j (hX.mem_toFinset.mpr hx)) (hj x)
  let L := (d.onWord I).comap ρ ⊓ (d.onWord I).comap (f.comp ρ)
  let g : CommAlgCat.of k L ⟶ R := CommAlgCat.ofHom L.val
  obtain ⟨y,rfl⟩ := hu g Subtype.val_injective fun z hz =>
    ⟨⟨z,hI (.inl ⟨_,hz,rfl⟩),hI (.inr ⟨_,hz,rfl⟩)⟩,rfl⟩
  have := s.hasSt
  have hr' : (m).Rational (f.comp ρ) := fun z => h.rat (hr z)
  rw [← hr'.v_comp, ← hr.v_comp]
  obtain ⟨c,a,b,ha,hb,fa,fb⟩ := P.spare p q I
  exact v_invariant_two h (ρ := ρ.comp g.hom) (fun _ => hr _) _ _ _ _ ha hb
    (fun z =>
      (congrArg f ((d.move_congr (q := 1) z.2.1 fa).trans (d.move_one _))).trans
      ((d.move_congr (q := 1) z.2.2 fb).trans (d.move_one _)).symm)
    (fun z => by rw [d.move_mul,d.move_mul,he]) y

end Scores

namespace Pairing.Metering

variable {k : Type} [Field k] [Points k] [Points.HeightAPI k] [Points.AccessAPI k]
  {K : Kit k} {m : Metering K}

/-- Compatibility under a movement with a clean column. -/
public lemma ModelsStable.compat {i} (h : m.ModelsStable i) (v : m.Valid)
    (f : K.R →ₐ[k] K.R)
    (hp : K.s.Pres K.s 1 f)
    (perp : ∀ x, K.s.rat x → m.perp (f x) = m.perp x)
    (col : ∃ p q, ∀ x, f (K.g.model.move p x) = K.g.model.move q x) :
    m.Compat m f (.id) := by
  have := v.regular
  have : K.meter.Carries K.meter.height := v.total
  have := v.play
  obtain ⟨p,q,he⟩ := col
  have height x (hx : K.s.rat x) : K.s.height (f x) = K.s.height x := by
    rw [hp.height hx, mul_one]
  have ht : K.meter.Through K.meter 1 f :=
    ⟨zero_le_one, map_one _, fun _ _ => map_mul .., hp.rat,0,fun x hx =>
      by change |K.s.height _ - 1*K.s.height _| ≤ _; rw [one_mul,height _ hx]; simp⟩
  refine ⟨hp.rat, ?_,height _, perp _,fun ρ hr _ x => ?_⟩
  · intro x hx hx'
    rwa [← K.s.rank_eq_one,hp.rank,mul_one,K.s.rank_eq_one] at hx'
  · have hr' : K.meter.Rational ρ := fun a => (hr a).rat
    change _ = m.vmap ρ x
    rw [← h ρ hr', ← h (f.comp ρ) (fun z => hp.rat (hr' z))]
    exact congrArg i (Scores.v_invariant ht p q he hr' x)
