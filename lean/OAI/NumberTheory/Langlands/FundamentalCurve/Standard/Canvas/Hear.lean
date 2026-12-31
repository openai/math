module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Hall.Music.Strum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Hall.Music.Performance

/-!
# Density by hearing cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory TimeGroup Shadow Via Forms Global Shape
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k]

open _root_.MeasureTheory

/-- Boundary null criterion. -/
def ThinCell {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (U : Set G) : Prop :=
  letI := borel G
  ∃ μ : Measure G, IsProbabilityMeasure μ ∧ μ.OuterRegular ∧ μ.IsMulLeftInvariant ∧
    μ (frontier U) = 0

namespace Hall.Music

variable {C : Canvas k} {D : C.Hall}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : D.Music H) (b : C.Baton)
  {S : Cof}

local notation "v" => M.v (i := mid S) trivial
local notation "pitM" => C.pit (mid S)
local notation "Y" => D.X (mid S)
local notation "X" => D.X (right S)

/-- Criterion for detecting every vector unramified at a standard stage.
Test *a single cell* of any flag (allowed to depend on the vector).
This is the input for density via averaging. -/
def Hears : Prop :=
  ∀ (S : Cof) (p : C.Plan (C.lane S)), Ramp p →
    ∀ y : H, (∀ u, C.proj S u = 1 → M.action u y = y) → y ≠ 0 →
      ∃ a : b.lab.Flag S S, ∃ w : (D.X (right S)).D, ∃ U : Set (C.GroupAt S),
        ThinCell U ∧ ∃ c : Global.Step (C.pit (mid S)),
          CellStep (a.value (by rfl) _ p) U c ∧
          ⟪y, M.v (i := mid S) trivial ((D.X (mid S)).act c ((D.jump _ p).travel w))⟫_ℂ ≠ 0

variable {M} {p : C.Plan (C.lane S)}

omit [Points k] in
private theorem flag_deck (f : b.lab.Flag S S)
    {u : C.K} {q} (h : DeckLift p u q) (x) :
    f.value (by rfl) _ p (C.image _ q x) =
      f.value (by rfl) _ p x * (C.proj S u)⁻¹ := by
  apply mul_right_cancel (b := C.proj S u)
  rw [inv_mul_cancel_right, ← f.through (by rfl) (C.loop (mid S) u) (C.lane S)]
  -- plan comp equality
  obtain ⟨e,t⟩ := h.square
  have eq : ∀ g (j : C.loop (mid S) u ≫ C.lane S = g),
      f.value (by rfl) _ (C.system.composePlan rfl q p) x =
        f.value (by rfl) g (C.system.composePlan j q p) x := by
    rintro _ rfl; rfl
  rw [eq _ e,t]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Domain of whole representatives. -/
def Domain (D : C.Hall) (i : Shape) (ι : Type) :
    Submodule ℂ (Col ι (D.X i).P) where
  carrier := {x | ∀ j, x j ∈ (D.X i).D}
  zero_mem' _ := (D.X i).D.zero_mem
  add_mem' := fun hx hy j => (D.X i).D.add_mem (hx j) (hy j)
  smul_mem' := fun t _ hx j => (D.X i).D.smul_mem t (hx j)

variable {b} (d : D.Active) (ρ : C.Role (right S) ι)
include d

/-- Use an alternative flag to weight a column. This stays in the image
of gauge pullback, since the flag differs by an observable edge. -/
private theorem dress (p : C.Plan (C.lane S)) (f : b.lab.Flag S S) :
    ∃ u : Gauge ι (Global.Step pitM),
      (∀ x, gmap (Steps.sample x) u = ρ ((f.value (by rfl) _ p x)⁻¹)) ∧
      ∀ (w : (X).D) (j : ι), ∃ z ∈ Domain D (right S) ι,
        D.cross b ρ _ p z =
          swing (Y).act u (PiLp.single 2 j ((D.jump _ p).travel w)) := by
  let E := Lab.edge b.solid (by rfl) (b.anchor S) f
  have h : (C.stage (right S)).Crisp
      (⟨fun x => ρ (E x), by fun_prop⟩ : C(C.Space (right S), Gauge ι ℂ)) :=
    (Lab.crisp_edge b.solid (by rfl) (b.anchor S) f).post ρ
  let t := D.jump _ p
  refine ⟨b.wear ρ _ p * t.gauges h.gauge, fun x => ?_, fun w j => ?_⟩
  · have eq : Global.loc t.f = C.image _ p := by unfold t; rw [d.base]; rfl
    rw [map_mul,b.wear_sample]
    change ρ (((b.anchor S).value (by rfl) _ p x)⁻¹) * ρ (E (Global.loc t.f x)) = _
    rw [eq, ← map_mul, Lab.edge_value, inv_mul_cancel_left]
  · let y : Col ι (X).P := PiLp.single 2 j w.val
    refine ⟨mv₂ (alg (X).act) h.gauge.val y, ?_, ?_⟩
    · obtain ⟨_,r⟩ := (Represents.iff_mem («X» := X) (x := y)).mpr (by
        intro i; simp only [y,PiLp.single_apply]; split; exact w.property; exact (X).D.zero_mem)
      exact (r.gauge h.gauge.val fun m n => d.regular _ (h.entry _ _)).mem
    · rw [Active.cross_eq, t.travel_act, ← mv₂_mul]
      change mv₂ _ _ (lines t.travel (PiLp.single 2 j w.val)) = _
      rw [lines_single]
      rfl

variable (s : M.Sound) (r : Ramp p)
  {x : Col ι H} (hx : x ∈ M.target ρ)
  (orth : ∀ z ∈ Domain D (right S) ι, ⟪x,M.extract b ρ p z⟫_ℂ = 0)
include s r hx orth

/-- Pairing against a dual witness vanishes after multiplication by one phase cell. -/
private theorem quiet (f : b.lab.Flag S S)
    {U c} (hu : CellStep (f.value (by rfl) _ p) U c) (thin : ThinCell U)
    (i) (w : (X).D) :
    ⟪x i, v ((Y).act c ((D.jump _ p).travel w))⟫_ℂ = 0 := by
  obtain ⟨u,sample,h⟩ := dress d ρ p f
  rw [M.unroll x u _ i c]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨z,m,e⟩ := h w j
  rw [← e]
  let π := f.value (by rfl) _ p
  have roll : Roll π (M.strum x (D.cross b ρ _ p z)) := by
    refine ⟨fun g => ?_, ?_, fun t => ?_⟩
    · exact Stage.Crisp.steps ((f.crisp_value (by rfl) _ p).post g)
    · rw [strum_one]; exact orth z m
    · obtain ⟨k,hk⟩ := C.D.circles.proj_surjective S.val (t⁻¹)
      change C.proj S k = _ at hk
      obtain ⟨q,l⟩ := r.deck k
      refine ⟨C.image _ q, fun y => ?_, fun c =>
        strum_turn d s hx k q (d.deck_cross b ρ l z) c⟩
      unfold π; rw [flag_deck b f l, hk, inv_inv]
  let := borel (C.GroupAt S)
  have : BorelSpace (C.GroupAt S) := ⟨rfl⟩
  obtain ⟨μ,prob,outer,inv,hz⟩ := thin
  let g : C(C.GroupAt S,ℂ) :=
    ⟨fun t => (ρ t).val j i,
      (continuous_subtype_val.comp ρ.continuous).matrix_elem _ _⟩
  have comp : u⁻¹.val j i = roll.back g := by
    refine Subtype.ext (ContinuousMap.ext fun y => ?_)
    have h' : gmap (Steps.sample y) u⁻¹ = ρ (π y) := by
      rw [map_inv,sample,map_inv,inv_inv]
    exact congrArg (fun m => m.val j i) h'
  rw [comp, roll.null_cell μ hu hz]

private theorem silent (hear : M.Hears b) : x = 0 := by
  refine PiLp.ext fun i => ?_
  by_contra ne
  obtain ⟨f,w,U,t,c,h,n⟩ := hear S p r (x i) (fun u m => by
    have e := hx u
    beta_reduce at e
    rw [m,map_one,Submonoid.coe_one, mix_one] at e
    exact congrArg (fun v' => v'.ofLp i) e) ne
  exact n (quiet d ρ s r hx orth f h t i w)

omit hx orth r
theorem Hears.repertoire [CompleteSpace H] (hear : M.Hears b) :
    M.Repertoire b := by
  intro S ι _ _ ρ p r x hx
  let V := (Domain D (right S) ι).map (M.extract b ρ p).toLinearMap
  change x ∈ V.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro w hw
  obtain ⟨y,hy,n,hn,rfl⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := M.target ρ) w
  have e : y = 0 := silent d ρ s r hy (fun z m => by
    have h := (Submodule.mem_orthogonal' _ _).mp hw (M.extract b ρ p z) ⟨z,m,rfl⟩
    have hm := Performance.extract_mem (b := b) ρ r d s z
    rw [inner_add_left, (Submodule.mem_orthogonal' _ _).mp hn _ hm, add_zero] at h
    exact h) hear
  rw [e,zero_add]
  exact (Submodule.mem_orthogonal' _ _).mp hn x hx

end Hall.Music
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
