module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Census
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.RamRigidity
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Uniqueness up to inner for stage-exact pointed field identifications
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Sites Shape

variable {k : Type} [Field k] (C : Canvas k)


/-- A pointed field identification as in FC:standard:bundles.
Underlying fiber set maps identically by convention; finite covers
in the associated-frame model with the common abstract fiber pointing. -/
structure Timetable where
  read {S X} [Finite X] :
    Sheeting (C.Band (right S)) X → Sheeting (AbsGal ℚ) X
  arrows {S X Y} [Finite X] [Finite Y]
      (σ : Sheeting (C.Band (right S)) X) (τ : Sheeting (C.Band (right S)) Y) (f) :
    SheetEquivariance (read σ) (read τ) f ↔ SheetEquivariance σ τ f
  change {S T X} [Finite X] (d : ok (right S) (right T))
      (σ : Sheeting (C.Band (right T)) X) :
    read (σ.comp (C.send d)) = read σ
  field (S) {F} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    (∃ (X : Type) (_ : Finite X) (σ : Sheeting (C.Band (right S)) X) (x : X),
      RepresentsField (read σ) x ι) ↔ OnStage F S
  all {X} [Finite X] (τ : Sheeting (AbsGal ℚ) X) :
    ∃ S, ∃ σ : Sheeting (C.Band (right S)) X, read σ = τ

variable {C} {S : Cof} {X Y : Type} [Finite X] [Finite Y]
    (σ : Sheeting (C.Band (right S)) X) (τ : Sheeting (C.Band (right S)) Y)

open GalCompact in
/-- The Census identification itself satisfies the criteria. -/
theorem Census.timetable [GalCompact C.K] (c : C.Census) :
    ∃ a : C.Timetable, ∀ ⦃S X⦄ [Finite X] (σ : Sheeting (C.Band (right S)) X),
      C.Services σ (a.read σ) := by
  choose r read uniq using (@Census.read _ _ _ _ c)
  refine ⟨⟨r, fun σ τ f => c.arrows f (read σ) (read τ), ?_, ?_, ?_⟩,
    @read⟩
  · exact fun d σ => (uniq _ _ (c.change d (read σ))).symm
  · intro S F _ _ ι
    rw [← c.occurs ι S]
    constructor
    · rintro ⟨X,_,σ,x,h⟩
      exact c.detects (read σ) h
    · exact fun h => ⟨_,inferInstanceAs (Finite (Leaves (KF C.K ι))),_,_,
        c.model ι h (read _)⟩
  · intro X _ τ
    obtain ⟨S,σ,h⟩ := c.complete τ
    exact ⟨S,σ,(uniq _ _ h).symm⟩

namespace Timetable

variable (a b : C.Timetable)

local notation "Γ" => AbsGal ℚ

/- For a comparison, first note that both identifications read the same
invariant subsets (via binary characteristic functions), hence same orbits. -/

private theorem boolean (S : Cof) g i :
    a.read (S := S) (X := Bool) 1 g i = i := by
  have := (a.arrows (S := S) (X := Bool) 1 1 (fun _ => i)).mpr
    (fun _ _ => rfl)
  exact (this g true).symm

private theorem orbit (g : Γ) (x : X) : ∃ h, b.read σ h x = a.read σ g x := by
  classical
  let f (y) := decide (∃ h, b.read σ h x = y)
  have : SheetEquivariance (a.read σ) (a.read (S := S) 1) f := by
    rw [a.arrows, ← b.arrows]
    intro h y
    rw [boolean]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨j,e⟩
      exact ⟨h⁻¹ * j, by rw [map_mul, map_inv, Shuffle.mul_apply, e, Shuffle.inv_apply_apply]⟩
    · rintro ⟨j,rfl⟩
      exact ⟨h * j, by rw [map_mul]; rfl⟩
  have t := this g x
  rw [boolean] at t
  exact (decide_eq_decide.mp t).mpr ⟨1, by simp⟩

omit [Finite X] [Finite Y] in
private theorem pair : ∃ ρ : Sheeting (C.Band (right S)) (X × Y),
    SheetEquivariance ρ σ Prod.fst ∧ SheetEquivariance ρ τ Prod.snd := by
  let f (z : Shuffle X × Shuffle Y) := Shuffle.ofPerm (Equiv.prodCongr z.1.toPerm z.2.toPerm)
  exact ⟨{
      toFun g := f (σ g, τ g)
      continuous_toFun := (continuous_of_discreteTopology (f := f)).comp
        (σ.continuous.prodMk τ.continuous)
      map_one' := by rw [map_one,map_one]; rfl
      map_mul' _ _ := by rw [map_mul,map_mul]; rfl
    }, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Candidate graph for the Galois automorphism. -/
private def Couple (g h : Γ) : Prop :=
  ∀ ⦃S X⦄ [Finite X] (σ : Sheeting (C.Band (right S)) X),
    a.read σ g = b.read σ h

/-- Surjectivity of first projection: compactness.
Each single pointed constraint can be met by orbits. Any two pointed
constraints are refined by a third: pass to common stage and take
product; both readings respect both projections. -/
private theorem mate (g : Γ) : ∃ h, Couple a b g h := by
  let tests : Set (Set Γ) := {t | ∃ (S : Cof) (X : Type) (_ : Finite X)
      (σ : Sheeting (C.Band (right S)) X) (x : X),
      t = {h | b.read σ h x = a.read σ g x}}
  have closed (t : tests) : IsClosed t.val := by
    rcases t with ⟨_,S,X,_,σ,x,rfl⟩
    exact (isClosed_discrete {p : Shuffle X | p x = _}).preimage (b.read σ).continuous
  have : Nonempty tests := by
    obtain ⟨S,_⟩ := a.all (X := Bool) 1
    exact ⟨⟨_,S,Bool,inferInstance,1,true,rfl⟩⟩
  suffices (⋂ t : tests, t.val).Nonempty by
    obtain ⟨h,ch⟩ := this
    refine ⟨h, ?_⟩
    intro S X _ σ
    exact (Shuffle.ext fun x =>
      Set.mem_iInter.mp ch ⟨_,S,X,inferInstance,σ,x,rfl⟩).symm
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_ (fun t => (closed t).isCompact) closed
  · rintro ⟨_,S,X,_,σ,x,rfl⟩ ⟨_,T,Y,_,τ,y,rfl⟩
    have s : ok (right (S.inter T)) (right S) := Set.inter_subset_left
    have t : ok (right (S.inter T)) (right T) := Set.inter_subset_right
    obtain ⟨ρ,u,v⟩ := pair (σ.comp (C.send s)) (τ.comp (C.send t))
    refine ⟨⟨_,S.inter T,X × Y,inferInstance,ρ,(x,y),rfl⟩,
      fun h w => ?_, fun h w => ?_⟩
    · have q := congrArg Prod.fst (show b.read ρ h (x,y) = a.read ρ g (x,y) from w)
      rw [(b.arrows ..).mpr u, (a.arrows ..).mpr u, b.change, a.change] at q
      exact q
    · have q := congrArg Prod.snd (show b.read ρ h (x,y) = a.read ρ g (x,y) from w)
      rw [(b.arrows ..).mpr v, (a.arrows ..).mpr v, b.change, a.change] at q
      exact q
  · rintro ⟨_,S,X,_,σ,x,rfl⟩
    exact orbit σ a b g x

private theorem find_open (s : Set Γ) (h : s ∈ nhds 1) : ∃ U : OpenSubgroup Γ, (U : Set Γ) ⊆ s := by
  obtain ⟨W,⟨m,o⟩,u⟩ := (nhds_basis_clopen (1 : Γ)).mem_iff.mp h
  obtain ⟨U,l⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one o m
  exact ⟨U,l.trans u⟩

/- Coset actions of open subgroups all occur.
So readings separate Galois elements, and read the topology too. -/

private theorem separates {g h : Γ} (eq : Couple a a g h) : g = h := by
  by_contra ne
  obtain ⟨U,l⟩ := find_open _
    (isOpen_compl_singleton.mem_nhds (show (1 : Γ) ∈ {g⁻¹ * h}ᶜ from Ne.symm (mt inv_mul_eq_one.mp ne)))
  obtain ⟨S,σ,v⟩ := a.all (leafAction U)
  have r : leafAction U (g⁻¹ * h) = 1 := by rw [← v, map_mul,map_inv,eq,inv_mul_cancel]
  have m := (fixes_leaf U (g⁻¹ * h)).mp (DFunLike.congr_fun r (↑(1 : Γ)))
  exact l m rfl

private theorem continuous (e : Γ ≃* Γ) (h : ∀ g, Couple a b g (e g)) : Continuous e := by
  apply continuous_of_continuousAt_one
  unfold ContinuousAt
  rw [map_one]
  intro s hs
  obtain ⟨U,l⟩ := find_open _ hs
  obtain ⟨S,σ,v⟩ := b.all (leafAction U)
  have n := (a.read σ).continuous.continuousAt (x := 1)
    (isOpen_discrete {1} |>.mem_nhds (by simp))
  rw [Filter.mem_map] at n ⊢
  filter_upwards [n] with g (eg : a.read σ g = 1)
  have r : leafAction U (e g) = 1 := by rw [← v, ← h, eg]
  exact l ((fixes_leaf U _).mp (DFunLike.congr_fun r (↑(1 : Γ))))


/-- Obtain Galois automorphism. -/
private theorem matching : ∃ e : Γ ≃ₜ* Γ, ∀ g, Couple a b g (e g) := by
  choose f hf using mate a b
  choose f' hf' using mate b a
  let e : Γ ≃* Γ := {
    toFun := f
    invFun := f'
    left_inv g := separates a (fun _ _ _ σ => ((hf g σ).trans (hf' _ σ)).symm)
    right_inv g := separates b (fun _ _ _ σ => ((hf' g σ).trans (hf _ σ)).symm)
    map_mul' g h := separates b (fun _ _ _ σ => by rw [← hf,map_mul,hf,hf,map_mul])
  }
  exact ⟨{ e with
    continuous_toFun := continuous a b e hf
    continuous_invFun := continuous b a e.symm hf' }, hf⟩

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  (ι : ClosureHom ℚ F) (κ : ClosureHom ℚ E)

include ι a in
/-- In particular all fields are hosted at some stage. -/
private theorem host : ∃ S, OnStage F S := by
  let U : OpenSubgroup Γ := ⟨ι.galMap.toMonoidHom.range,ι.isOpen_range ι.finite⟩
  obtain ⟨S,σ,h⟩ := a.all (leafAction U)
  refine ⟨S,(a.field S ι).mp ⟨_,inferInstance,σ,↑(1 : Γ),?_⟩⟩
  rw [h]
  exact ⟨⟨inferInstance,MulAction.exists_smul_eq Γ⟩,fixes_leaf U⟩

/-- Thus if the coupling automorphism matches fields, it must preserve
stage membership by the criterion, hence each unramified prime
(append that prime to a hosting stage). -/
private theorem unram (e : Γ ≃ₜ* Γ) (h : ∀ g, Couple a b g (e g))
    (maps : ∀ g, g ∈ Set.range ι.galMap ↔ e g ∈ Set.range κ.galMap)
    (p : FinPlace ℚ) (v : p.Unram F) :
    p.Unram E := by
  obtain ⟨q,rfl⟩ := FinPlace.ratEquiv.symm.surjective p
  obtain ⟨S,s⟩ := host a ι
  let T : Cof := ⟨insert q S.val, S.property.subset
    (Set.compl_subset_compl.mpr (Set.subset_insert ..))⟩
  have ok : OnStage F T := by
    rintro p (rfl | hp)
    · exact v
    · exact s p hp
  obtain ⟨X,_,σ,x,⟨ne,t⟩,w⟩ := (a.field T ι).mpr ok
  have m : RepresentsField (b.read σ) x κ := by
    refine ⟨⟨ne, ?_⟩, ?_⟩
    · intro x y
      obtain ⟨g,rfl⟩ := t x y
      exact ⟨e g, by rw [h]⟩
    · intro g
      obtain ⟨g,rfl⟩ := e.surjective g
      rw [← h, w, maps]
  exact (b.field T κ).mp ⟨X,inferInstance,σ,x,m⟩ q (Set.mem_insert ..)

/-- Categorical uniqueness up to inner for pointed stage-exact field identifications. -/
theorem unique (r : RamRigidity) :
    ∃ u : Γ, ∀ ⦃S X⦄ [Finite X] (σ : Sheeting (C.Band (right S)) X) (g),
      a.read σ g = b.read σ (u * g * u⁻¹) := by
  obtain ⟨e,h⟩ := matching a b
  have rigidity : ∃ u, ∀ g, e g = u * g * u⁻¹ := by
    apply r e
    intro F E _ _ _ _ ι κ maps p
    refine ⟨unram a b ι κ e h maps p, unram b a κ ι e.symm ?_ ?_ p⟩
    · intro g S X _ σ
      obtain ⟨g,rfl⟩ := e.surjective g
      rw [e.symm_apply_apply,h g σ]
    · intro g
      rw [maps,e.apply_symm_apply]
  obtain ⟨u,hu⟩ := rigidity
  exact ⟨u,fun _ _ _ σ g => by rw [h g σ,hu]⟩

end Timetable
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
