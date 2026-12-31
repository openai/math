module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Logic
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window

/-!
# Reading by local coverage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Filter Analysis.Langlands.Square Set Topology
open scoped Classical

variable {B : Bank} [Basis B] {A : AL} {m : Model B} {s : Cut}
    {x : Ω → A} {W : Image → Em B.geo A}
    {k : ℕ} {l : Mode} {w b : ℝ}
    (K : Glass B k (Fits l w b) W)
    {f g : Image}

include K in
lemma localize (hf : Fits l w b f) (hg : Fits l w b g) (hs : MeasurableSet s)
    (tx : m.TypeOn s x) (hx : m.Read (W g) x)
    (le : ∀ᵐ z ∂rays, z.1 ∈ s → f z ≤ g z) :
    m.Read (W f) x := by
  obtain ⟨a,n,t⟩ := hf.bound
  have i := hf.inf hg.toFrame
  let v := patch sᶜ a
  have r : Reg v := reg_patch hs.compl a
  have p : ∀ᵐ z ∂ω, 0 ≤ v z := .of_forall (indicator_nonneg (fun _ _ => n))
  have c := hf.collar r p
  have e : f =ᵐ[rays] (f ⊓ g) ⊔ collar f v := by
    filter_upwards [t,le] with z h k
    simp only [Pi.sup_apply,Pi.inf_apply,collar]
    by_cases z' : z.1 ∈ s
    · simp [k z']
    · have h' : f z ≤ v z.1 := by simpa [v,patch,z']
      simp [h']
  rw [K.ae_window hf e, K.sup_window i c (hf.congr e),Model.read_sup,K.collar_window hf r p]
  exact ⟨hx.mono (K.mono i hg (.of_forall fun _ => min_le_right ..)),
    ((tx a n).read A id).mono inf_le_right⟩


open TopologicalSpace in
private lemma subcover (P : Image → Prop) (c : ∀ f, P f → Continuous f)
    (z : P 0) (m : ∀ f g, P f → P g → P (f ⊔ g)) :
    ∃ q : ℕ → Image, (∀ n, P (q n)) ∧
      ∀ f, P f → ∀ x a, a < f x → ∀ᶠ n in atTop, a < q n x := by
  obtain ⟨s,k,u⟩ := isOpen_iUnion_countable
    (fun f : Subtype P => {z : Xi × ℝ | z.2 < f.1 z.1})
    (fun f => isOpen_lt continuous_snd ((c _ f.2).comp continuous_fst))
  obtain ⟨d,v⟩ := (k.insert ⟨0,z⟩).exists_surjective (insert_nonempty ..)
  let q n := (Finset.range (n+1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
    (fun i => (d i).1.1)
  refine ⟨q,fun n => Finset.sup'_induction _ _ (fun _ h _ => m _ _ h)
    (fun i _ => (d i).1.2),fun f p x a h => ?_⟩
  have vmem := Set.mem_of_mem_of_subset (x := (x,a)) (mem_iUnion.mpr ⟨⟨f,p⟩,h⟩) u.ge
  obtain ⟨g,i,j⟩ := mem_iUnion₂.mp vmem
  obtain ⟨b,e⟩ := v ⟨g,Or.inr i⟩
  have t : a < (d b).1.1 x := by rw [e]; exact j
  exact (eventually_ge_atTop b).mono fun _ l =>
    t.trans_le (Finset.le_sup' (fun n => (d n).1.1) (Finset.mem_range.mpr (Nat.lt_succ_of_le l)) x)

include K in
lemma local_cover (hf : Fits l w b f) (hs : MeasurableSet s)
    (tx : m.TypeOn s x)
    (h : ∀ᵐ z ∂rays, z.1 ∈ s → ∀ a, 0 ≤ a → a < f z →
      ∃ g, Continuous g ∧ Frame g ∧ m.Read (W (f ⊓ g)) x ∧ a < g z) :
    m.Read (W f) x := by
  obtain ⟨q,b,u⟩ := subcover
    (fun g => Continuous g ∧ Frame g ∧ m.Read (W (f ⊓ g)) x)
    (fun _ => And.left)
    (by
      refine ⟨continuous_const,frame_zero,?_⟩
      rw [K.ae_window (hf.inf frame_zero) (g := 0) (hf.nonneg.mono fun _ n => min_eq_right n),
        K.zero]
      have r := reg_patch hs.compl 0
      exact ((tx 0 le_rfl).read A id).mono (B.c_le_shade _ r
        (.of_forall (indicator_nonneg (fun _ _ => le_rfl)))))
    (by
      rintro _ _ ⟨c,j,r⟩ ⟨d,k,a⟩
      have t := hf.inf (j.sup k)
      refine ⟨c.sup d,j.sup k,?_⟩
      rw [inf_sup_left] at t ⊢
      rw [K.sup_window (hf.inf j) (hf.inf k) t]
      exact Model.read_sup.mpr ⟨r,a⟩)
  let t := (Prod.fst ⁻¹' s).indicator f
  have fit := hf.indicator (measurable_fst hs)
  have ft n := fit.inf (b n).2.1
  have hq : Tendsto (fun n => W (t ⊓ q n)) atTop (𝓝 (W t)) := by
    refine tends_window (tends_L2 _ fit.integrable_sq fit.meas (fun n => (ft n).meas)
      (fun n => (ft n).nonneg.mono fun _ j => ⟨j,min_le_left ..⟩) ?_) _
        (fun n => K.dist_sq (ft n) fit (by simpa using fit))
    filter_upwards [h,MeasureTheory.ae_all_iff.mpr (fun n => (ft n).nonneg)] with z i j
    refine tendsto_order.2 ⟨fun a l => ?_,fun _ l =>
      .of_forall fun _ => lt_of_le_of_lt (min_le_left ..) l⟩
    rcases lt_or_ge a 0 with n|n
    · exact .of_forall fun k => n.trans_le (j k)
    have v := n.trans_lt l
    simp only [indicator] at v
    split at v
    · rename_i m
      obtain ⟨g,c,b,e,x⟩ := i m a n (by rwa [indicator_of_mem m] at l)
      exact (u g ⟨c,b,e⟩ z a x).mono fun _ => lt_min l
    · exact (lt_irrefl _ v).elim
  refine localize K hf fit hs tx (Model.Read.limit _ hq (.of_forall fun n =>
    (b n).2.2.mono (K.mono (ft n) (hf.inf (b n).2.1) ?_))) (.of_forall fun z k =>
      (indicator_of_mem (show z ∈ Prod.fst ⁻¹' s from k) f).ge)
  filter_upwards [hf.nonneg] with z i
  refine min_le_min ?_ le_rfl
  simp only [t,indicator]; split <;> simp [i]

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
