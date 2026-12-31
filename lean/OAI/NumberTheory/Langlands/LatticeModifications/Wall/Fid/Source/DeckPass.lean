module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.Atlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Firm
public import OAI.NumberTheory.Langlands.AG.ECy.Clip
import OAI.NumberTheory.Langlands.AG.ECy.Push
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Full special cycle and selected cycle
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source

open AG Space _root_.CategoryTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)] {S : Shape R} {O : Layer S}
  [NeZero O.level] {σ : Type} [Fintype σ]

/-- Deck recipe checkpoints. -/
structure Pass (Y : Deck O σ) (d : ℕ) : Prop where
  firm : Y.Firm d
  count : (O.count d : ℤ) = O.fdim d
  dim : DimLE Y.space (O.fdim d + 1)
  sp : DimLE Y.special.space (O.fdim d)
  pixel (s : Y.special.gd.Pixel) :
    Charted s.space ∧ DimLE s.space (O.fdim d) ∧
    ClosedImm s.inc ∧ Set.range (ptMap s.inc) = s.set

  via : ViaDeck Y (O.fdim d)
  flow : ∃! θ : ECy Y.space (O.fdim d + 1), Y.Flow θ
  wet (s : Y.special.gd.Pixel) : ∃! z : ECy s.space (O.fdim d), Y.Wet s z
  clip (θ : ECy Y.space (O.fdim d + 1)) (h : Y.Flow θ)
    (s : Y.special.gd.Pixel) (z : ECy s.space (O.fdim d)) :
    Y.Wet s z ↔ ECy.push s.inc z = ECy.clip s.set (Y.fall θ (O.fdim d))

open AG.ECy
variable [ChartDimAPI R.k] [ECyAPI R.k] {Y : Deck O σ} {d : ℕ}

lemma pass_of_flow (f : Y.Firm d) (v : ViaDeck Y (O.fdim d))
    (hflow : DimLE Y.space (O.fdim d + 1) → ∃! θ : ECy Y.space (O.fdim d + 1), Y.Flow θ) : Pass Y d := by
  classical
  have e : O.fdim d = (O.count d : ℤ) := (O.count_eq d).symm
  have d₁ : DimLE Y.space (O.fdim d + 1) := by
    rw [e, ← Nat.cast_add_one]
    have := f.charted.quasiSober
    exact f.pure.dim_le
  have d₂ : DimLE Y.special.space (O.fdim d) := by
    rw [e]
    have := f.sp.quasiSober
    exact f.pure_sp.dim_le
  have u (s : Y.special.gd.Pixel) : Charted s.space :=
    f.sp.red s.closed.isLocallyClosed
  have c (s : Y.special.gd.Pixel) : ClosedImm s.inc := f.sp.red_closed s.closed
  have sd (s : Y.special.gd.Pixel) : DimLE s.space (O.fdim d) :=
    (u s).dimLE_immersion f.sp (ChartDimAPI.closed_immersion (c s)) d₂
  have flow := hflow d₁
  have clip (θ : ECy Y.space (O.fdim d + 1)) (h : Y.Flow θ)
      (s : Y.special.gd.Pixel) (z : ECy s.space (O.fdim d)) :
      Y.Wet s z ↔ ECy.push s.inc z = ECy.clip s.set (Y.fall θ (O.fdim d)) := by
    constructor
    · rintro ⟨φ,h',l⟩
      obtain rfl := flow.unique h h'
      refine ext_coeff f.sp d₂ fun x hx => ?_
      rw [coeff_clip f.sp d₂ _ _ _ hx]
      split
      · exact l _ ‹_› hx
      · apply coeff_push_of_notMem f.sp (u s) (.of_closedImm (u s) f.sp (c s)) d₂ (sd s) hx
        rw [s.range]
        assumption
    · intro l
      refine ⟨θ,h,fun x m hx => ?_⟩
      rw [l, coeff_clip f.sp d₂ _ _ _ hx, ite_eq_left m]
  refine ⟨f,e.symm,d₁,d₂,fun s => ⟨u s,sd s,c s,s.range⟩,v,flow,?_,clip⟩
  intro s
  obtain ⟨θ,h⟩ := flow.exists
  have a : ECy.push s.inc (part s.inc (ECy.clip s.set (Y.fall θ (O.fdim d)))) =
      ECy.clip s.set (Y.fall θ (O.fdim d)) :=
    push_part_of_support f.sp (u s) (c s) d₂ fun x m hx => by
      rw [s.range] at m
      rw [coeff_clip f.sp d₂ _ _ _ hx, ite_eq_right m]
  exact ⟨_, (clip θ h s _).mpr a, fun z w =>
    push_injective f.sp (u s) (c s) d₂ (((clip θ h s z).mp w).trans a.symm)⟩

private theorem from_dense {k : Type} [Field k]
    [BM (Space k)] [Biv (Space k)] [ChartChow k] [ChartDimAPI k] [ECyAPI k]
    {X A : Space k} {n : ℤ} {g : X ⟶ A} {s : Set X.Pt}
    (hx : Charted X) (dx : DimLE X n) (hs : IsOpen s) (ds : Dense s)
    (hg : Etale ((X.onSet s).ι ≫ g)) (z : ECy A n) :
    ∃! θ : ECy X n, ∀ {U : Space k} (u : U ⟶ X), PQPChart u → Set.range (ptMap u) ⊆ s →
      eval u θ = eval (u ≫ g) z := by
  let i := (X.onSet s).ι
  have hi : OpenImm i := openImm_onSet hs
  have e : Set.range (ptMap i) = s := range_ptMap_onSet _
  have ch := hx.openImm hi
  obtain ⟨θ,h⟩ := pull_surjective hx ch hi.etale dx hi.pt.injective (ECy.pull (i ≫ g) z)
  refine ⟨θ, ?_, ?_⟩
  · intro U u hu gen
    let v := hi.lift u (gen.trans e.ge)
    have p : v ≫ i = u := hi.lift_fac _ _
    have hv : PQPChart v :=
      ⟨hu.domain, ChartedAPI.etale_of_comp (p.symm ▸ hu.etale : Etale (v ≫ i)) hi.etale⟩
    rw [← p, ← eval_pull hi.etale hv, Category.assoc, h, eval_pull hg hv]
  intro θ' h'
  apply pull_injective hx ch hi.etale dx (ch.hits_dense hx (ds.mono e.ge) dx)
  apply ECy.ext
  intro U v hv
  have gen : Set.range (ptMap (v ≫ i)) ⊆ s := by
    rintro _ ⟨p,rfl⟩
    rw [ptMap_comp]
    exact e.le (Set.mem_range_self _)
  rw [h, eval_pull hi.etale hv, eval_pull hg hv, h' _ (hv.comp hi.etale) gen, Category.assoc]

variable [FlatBasic R.k] [ChowPointAPI R.k] [ChowModelAPI R.k]

lemma pass (f : Y.Firm d) (v : ViaDeck Y (O.fdim d)) : Pass Y d := by
  apply pass_of_flow f v
  intro dx
  have a := v.origin
  obtain ⟨z,hz⟩ := a.fundamental.exists
  have gz : z ∈ grade _ (O.fdim d + 1) := by
    have := a.perf.qcSepScheme
    have := a.qp
    have := a.flat.rep.source
    apply a.pe.bequiv.reflect (.id_horiz _)
    rw [hz, ← v.dim_eq]
    exact fundamental_grade a.flat
  obtain ⟨w,hw⟩ := exists_eval_id a.perf gz
  have hs : IsOpen Y.generic := by
    rw [f.generic]
    exact (Y.timeSec.isClosed_zeroSet (QC.unit_isLine _).isBundle).isOpen_compl
  have hg : Etale ((Y.space.onSet Y.generic).ι ≫ deckCoords Y) := by
    rw [deckCoords, ← Category.assoc]
    exact ChartedAPI.etale_comp
      (f.raw _ (openImm_onSet hs).etale (range_ptMap_onSet _).le) v.chart.etale
  have r := from_dense f.charted dx hs f.dense hg w
  refine (existsUnique_congr fun θ => ?_).mpr r
  rw [v.formula z hz]
  apply forall_congr'; intro U
  apply forall_congr'; intro u
  apply forall_congr'; intro hu
  apply forall_congr'; intro gen
  rw [← hw, etPull_eval_id a.perf (v.charts u hu gen)]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source
