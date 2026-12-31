module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Probe
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Approx

/-!
# Reference sequences

Using density and attainment, choose a linear system of sequences of
global lifts whose profiles approximate a given one; subtracting those
will allow us to use near-zero-profile estimates.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands

open CategoryTheory FundamentalCurve Forms Sites Filter Topology

variable {k : Type} [Field k] [Points k] {D : Display k}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {V : Type} [AddCommGroup V] [Module ℝ V] [Lattice V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (U : Setup D V) (h : H →ₗ[ℝ] Γₘ U.family.O)
  (wT : PSquare ℝ H →L[ℝ] W) (wP : V →ₗ[ℝ] W)


/-- Error rate. -/
def slip (i : ℕ) : ℚ := ((i:ℚ)+1)⁻¹

lemma slip_nonneg : 0 ≤ slip := fun i => by unfold slip; positivity

@[simp] lemma cast_slip (i) : (slip i : ℝ) = ((i:ℝ)+1)⁻¹ := by simp [slip]

lemma slip_zero : Tendsto (fun i => (slip i : ℝ)) atTop (𝓝 0) := by
  simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Reference relation: profiles converge at given rate, and weights converge. -/
def Reference (p : V) (d : ℕ → Γₘ U.ds) : Prop :=
  ∃ ρ : V, 0 ≤ ρ ∧ ∃ q : ℕ → V, (∀ i, |p - q i| ≤ (slip i : ℝ) • ρ) ∧
    ∃ t : ℕ → PSquare ℝ H, Tendsto (fun i => wT (t i)) atTop (𝓝 (wP p)) ∧
      ∀ i X, U.red.Presented (U.ticket h X (t i)) (q i) ((d i).app X)


variable {U h wT wP} {Y : D.Test}

lemma Alibi.reference (a : U.Alibi Y h wT wP) (hy : ∀ X, Nonempty (X ⟶ Y)) (p) :
    ∃ d, U.Reference h wT wP p d := by
  obtain ⟨ρ,hρ,q,hq,hv,ht⟩ := a.tune p
  choose t hv using hv
  choose d hd hp using fun i => a.attain _ _ (hv i)
  refine ⟨d,ρ,hρ,q,by simpa, t,by simpa [hv], fun i X => ?_⟩
  refine ⟨?_,(hd i).ready U.star X⟩
  obtain ⟨f⟩ := hy X
  rw [← ticket_nat U h f,← (d i).natural f]
  exact (hp i).res f

variable {p p' : V} {d d' : ℕ → Γₘ U.ds}

section
variable [IsOrderedAddMonoid V] [IsOrderedModule ℝ V]

omit [IsOrderedModule ℝ V] in
lemma Reference.add (hx : U.Reference h wT wP p d) (hy : U.Reference h wT wP p' d') :
    U.Reference h wT wP (p+p') (d+d') := by
  obtain ⟨_,hr,q,hq,t,ht,h⟩ := hx
  obtain ⟨_,hr',q',hq',t',ht',h'⟩ := hy
  refine ⟨_,add_nonneg hr hr',fun i => q i + q' i,fun i => ?_,fun i => t i + t' i,
    by simpa using ht.add ht', fun i X => ?_⟩
  · rw [add_sub_add_comm,smul_add]
    exact (abs_add_le ..).trans (add_le_add (hq i) (hq' i))
  · rw [map_add]; exact (h i X).add (h' i X)


omit [IsOrderedAddMonoid V] in
lemma Reference.smul (hx : U.Reference h wT wP p d) (c : ℝ) :
    U.Reference h wT wP (c • p) (c • d) := by
  obtain ⟨_,hr,q,hq,t,ht,h⟩ := hx
  refine ⟨_,smul_nonneg (abs_nonneg c) hr,fun i => c • q i,fun i => ?_,fun i => c • t i,
    by simpa using ht.const_smul c,fun i X => ?_⟩
  · rw [← smul_sub,smul_comm]
    exact (Packet.abs_smul_le ..).trans (smul_le_smul_of_nonneg_left (hq i) (abs_nonneg _))
  · rw [map_smul]; exact (h i X).smul c

lemma Alibi.linear_reference (a : U.Alibi Y h wT wP) (hy : ∀ X, Nonempty (X ⟶ Y)) :
    ∃ r : V →ₗ[ℝ] (ℕ → Γₘ U.ds), ∀ p, U.Reference h wT wP p (r p) := by
  have z : U.Reference h wT wP 0 0 := by
    obtain ⟨_,hx⟩ := a.reference hy 0
    simpa using hx.smul 0
  let S : Submodule ℝ (V × (ℕ → Γₘ U.ds)) :=
    { carrier := {x | U.Reference h wT wP x.1 x.2}
      zero_mem' := z
      add_mem' := Reference.add
      smul_mem' := fun c _ h => Reference.smul h c }
  let fst := (LinearMap.fst ..).comp S.subtype
  have hs : Function.Surjective fst := fun p =>
    let ⟨d,h⟩ := a.reference hy p
    ⟨⟨(p,d),h⟩,rfl⟩

  obtain ⟨g,e⟩ := Module.projective_lifting_property fst .id hs
  refine ⟨((LinearMap.snd ..).comp S.subtype).comp g,fun p => ?_⟩
  have h : U.Reference h wT wP (fst (g p)) _ := (g p).property
  have he : fst (g p) = p := DFunLike.congr_fun e p
  rw [he] at h; exact h


end

variable (h) (r : V →ₗ[ℝ] (ℕ → Γₘ U.ds))

/-- Valuation residual. -/
def residue (X : D.Test) (n : ℕ) : VAt (U.Lo h) X →ₗ[ℝ] VAt U.ds X :=
  let ref := (Γₘ.eval X).comp ((LinearMap.proj n).comp (r.comp (LinearMap.snd ℝ (PSquare ℝ H) V)))
  (LinearMap.snd ℝ _ (VAt U.ds X) - ref.comp (LinearMap.fst ..)).comp
    ((U.red.lsub (U.coupling h)).on X).subtype

variable {h}

lemma residue_eq (n) (x : VAt (U.Lo h) Y) :
    residue h r Y n x = x.val.2 - (r x.val.1.2 n).app Y := rfl

lemma residue_res {X} (f : X ⟶ Y) (n) (x : VAt (U.Lo h) Y) :
    residue h r X n (resm _ f x) = resm _ f (residue h r Y n x) := by
  rw [residue_eq,residue_eq,map_sub]
  exact congrArg ((resm U.ds f x.val.2) - ·) ((r x.val.1.2 n).natural f).symm


lemma residue_lift (hr : ∀ p, U.Reference h wT wP p (r p))
    (x : VAt (U.Lo h) Y) :
    ∃ ρ : V, 0 ≤ ρ ∧ ∃ p : ℕ → V, (∀ i, |p i| ≤ (slip i : ℝ) • ρ) ∧
      ∀ i, ∃ t, U.red.Lifted t (p i) (residue h r Y i x) := by
  obtain ⟨_,hρ,q,hq,_,_,hp⟩ := hr x.val.1.2
  refine ⟨_,hρ,fun i => _ - q i,hq,fun i => ?_⟩
  exact ⟨_,((U.red.mem_lsub _).mp x.property).sub (hp i Y).lifted⟩

lemma residue_raw (hr : ∀ p, U.Reference h wT wP p (r p))
    {x : VAt (U.Lo h) Y} (hx : Raw x) :
    ∃ t : ℕ → PSquare ℝ H,
      Tendsto (fun i => wT (t i)) atTop (𝓝 (wT x.val.1.1 - wP x.val.1.2)) ∧
      ∀ i, ∃ p, U.ext.Presented (U.ticket h Y (t i)) p (residue h r Y i x) := by
  obtain ⟨_,_,_,_,t,ht,hp⟩ := hr x.val.1.2
  refine ⟨fun i => _ - t i, by simpa using ht.const_sub (wT x.val.1.1), fun i => ?_⟩
  rw [map_sub]
  exact ⟨_,hx.sub (hp i Y).1⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
