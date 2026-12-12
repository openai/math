import OAI.Geometry.Skein.FramedFamily.SmoothExtension

/-!
Local transport along a compact interval determines a unique composite. Finite families of
separating maps give an injective immersion on a compact set.
-/

namespace OAI

noncomputable section

open Set Filter _root_.Topology

variable {T C : Type*} [ConditionallyCompleteLinearOrder T]
    [DenselyOrdered T] [TopologicalSpace T] [OrderTopology T]

/-- Induct across an interval with cuts in an arbitrary dense range. -/
theorem Topology.IntervalSubdivision.of_local {τ : C → T} (h : DenseRange τ)
    (P : ∀ x y, τ x < τ y → Prop)
    {a b} (ab : τ a < τ b)
    (trans : ∀ x y z h₁ h₂, τ a ≤ τ x → τ z ≤ τ b →
      P x y h₁ → P y z h₂ → P x z (lt_trans h₁ h₂))
    (small : ∀ t ∈ Icc (τ a) (τ b), ∃ U ∈ 𝓝 t, ∀ x y xy,
      τ a ≤ τ x → τ y ≤ τ b → Icc (τ x) (τ y) ⊆ U → P x y xy) :
    P a b ab := by
  let S := τ '' {x | τ x < τ b ∧ (x = a ∨ ∃ h, P a x h)}
  let t := sSup S
  have i : τ a ∈ S := ⟨a, ⟨ab, Or.inl rfl⟩, rfl⟩
  have ne : S.Nonempty := ⟨_, i⟩
  have j : τ b ∈ upperBounds S := by rintro _ ⟨x,h,rfl⟩; exact h.1.le
  have bd : BddAbove S := ⟨_, j⟩
  have tj : t ≤ τ b := csSup_le ne j
  obtain ⟨U, u, g⟩ := small t ⟨le_csSup bd i, tj⟩
  obtain ⟨_, m, r⟩ := mem_closure_iff_nhds.mp (csSup_mem_closure ne bd)
      _ (ordConnectedComponent_mem_nhds.mpr u)

  have xt := le_csSup bd r
  obtain ⟨x, ⟨xb, rx⟩, rfl⟩ := r
  have k : Icc (τ x) t ⊆ U :=
    uIcc_of_ge xt ▸ mem_ordConnectedComponent.mp m
  have ext (y) (xy : τ x < τ y) (yb : τ y ≤ τ b)
      (l : Icc (τ x) (τ y) ⊆ U) : ∃ h, P a y h := by
    rcases rx with rfl|⟨ax,p⟩
    · exact ⟨xy, g _ _ xy le_rfl yb l⟩
    exact ⟨_, trans _ _ _ ax xy le_rfl yb p (g _ _ xy ax.le yb l)⟩
  rcases tj.eq_or_lt with e|lt
  · exact (ext b xb le_rfl (e ▸ k)).choose_spec
  obtain ⟨r, ⟨tr, rb⟩, z⟩ := exists_Ico_subset_of_mem_nhds' u lt
  obtain ⟨y, ty, yr⟩ := h.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr tr)
  have yb := yr.trans_le rb
  have my : τ y ∈ S := by
    refine ⟨y, ⟨yb, Or.inr (ext y (xt.trans_lt ty) yb.le ?_)⟩, rfl⟩
    rw [← Icc_union_Icc_eq_Icc xt ty.le]
    exact union_subset k ((Icc_subset_Ico_right yr).trans z)
  exact (ty.not_ge (le_csSup bd my)).elim

variable {W : Type*}

structure Topology.IntervalSubdivision.Transport (τ : C → T) (A : C → C → Type*)
    (comp : ∀ {x y z}, A y z → A x y → A x z)
    (U : W → Set T) where
  injective : Function.Injective τ
  dense : DenseRange τ
  assoc : ∀ {w x y z} (h : A y z) (g : A x y) (f : A w x),
    comp (comp h g) f = comp h (comp g f)
  cover : ∀ t, ∃ w, U w ∈ 𝓝 t
  piece : ∀ w {x y}, τ x < τ y → Icc (τ x) (τ y) ⊆ U w → A x y
  split : ∀ w {x y z} (a : τ x < τ y) (b : τ y < τ z)
    (h : Icc (τ x) (τ z) ⊆ U w), piece w (lt_trans a b) h =
      comp (piece w b ((Icc_subset_Icc a.le le_rfl).trans h))
        (piece w a ((Icc_subset_Icc le_rfl b.le).trans h))
  match_near : ∀ w w' t, t ∈ U w → t ∈ U w' →
    ∃ V ∈ 𝓝 t, ∀ (x y) (a : τ x < τ y), Icc (τ x) (τ y) ⊆ V →
      ∀ h h', piece w a h = piece w' a h'

namespace Topology.IntervalSubdivision.Transport

variable {τ : C → T} {A : C → C → Type*}
    {comp : ∀ {x y z}, A y z → A x y → A x z} {U : W → Set T}
    (P : Transport τ A comp U) {x y z : C}

inductive IsComposite : ∀ {x y}, τ x < τ y → A x y → Prop
  | piece (w : W) {x y : C} (a : τ x < τ y) (h : _) : IsComposite a (P.piece w a h)
  | join {x y z : C} {a : τ x < τ y} {b : τ y < τ z} {f : _} {g : _} :
    IsComposite a f → IsComposite b g → IsComposite (lt_trans a b) (comp g f)

theorem pieces_eq (w w' : W) (xy : τ x < τ y)
    (h : Icc (τ x) (τ y) ⊆ U w) (h' : Icc (τ x) (τ y) ⊆ U w') :
    P.piece w xy h = P.piece w' xy h' := by
  refine of_local P.dense (fun _ _ a => ∀ h h', P.piece w a h = P.piece w' a h')
    xy ?_ ?_ h h'
  · intro _ _ _ a b _ _ l r _ _
    rw [P.split w a b, P.split w' a b]
    exact congrArg₂ comp (r _ _) (l _ _)
  · intro t m
    obtain ⟨V, v, p⟩ := P.match_near w w' t (h m) (h' m)
    exact ⟨V, v, fun x y a _ _ => p x y a⟩

variable {P}

theorem IsComposite.eq_piece {xy : τ x < τ y} {f} (m : P.IsComposite xy f) (w : W)
    (h : Icc (τ x) (τ y) ⊆ U w) : f = P.piece w xy h := by
  induction m with
  | piece => exact P.pieces_eq ..
  | @join _ _ _ a b _ _ _ _ l r =>
    rw [P.split w a b]
    exact congrArg₂ comp (r _) (l _)

omit [DenselyOrdered T] [OrderTopology T] in
theorem IsComposite.split {xz : τ x < τ z} {u}
    (m : P.IsComposite xz u) (xy : τ x < τ y) (yz : τ y < τ z) :
    ∃ f g, P.IsComposite xy f ∧ P.IsComposite yz g ∧ u = comp g f := by
  induction m with
  | piece w a h => exact ⟨_,_,.piece w xy _,.piece w yz _,P.split w xy yz h⟩
  | @join x k z a b _ _ s t l r =>
    rcases lt_trichotomy (τ y) (τ k) with lt|eq|gt
    · obtain ⟨_, _, sf, sg, rfl⟩ := l xy lt
      exact ⟨_, _, sf, .join sg t, (P.assoc ..).symm⟩
    · obtain rfl := P.injective eq
      exact ⟨_, _, s, t, rfl⟩
    · obtain ⟨_, _, tf, tg, rfl⟩ := r gt yz
      exact ⟨_, _, .join s tf, tg, P.assoc ..⟩

theorem IsComposite.unique {xy : τ x < τ y} {f g}
    (m : P.IsComposite xy f) (n : P.IsComposite xy g) : f = g := by
  induction m with
  | piece => exact (n.eq_piece ..).symm
  | @join _ _ _ a b _ _ _ _ l r =>
    obtain ⟨_, _, nf, ng, rfl⟩ := n.split a b
    exact congrArg₂ comp (r ng) (l nf)

variable (P)

theorem exists_composite (xy : τ x < τ y) : ∃ f, P.IsComposite xy f := by
  refine of_local P.dense (fun _ _ a => ∃ f, P.IsComposite a f) xy
    (fun _ _ _ _ _ _ _ ⟨_, s⟩ ⟨_, t⟩ => ⟨_, .join s t⟩) ?_
  intro t _
  obtain ⟨w, h⟩ := P.cover t
  exact ⟨_, h, fun _ _ a _ _ i => ⟨_, .piece w a i⟩⟩

def transport (xy : τ x < τ y) : A x y := (P.exists_composite xy).choose

theorem isComposite_transport (xy : τ x < τ y) : P.IsComposite xy (P.transport xy) :=
  (P.exists_composite xy).choose_spec

theorem transport_piece (w : W) (xy : τ x < τ y) (h : Icc (τ x) (τ y) ⊆ U w) :
    P.transport xy = P.piece w xy h :=
  (P.isComposite_transport xy).eq_piece w h

theorem transport_split (xy : τ x < τ y) (yz : τ y < τ z) :
    P.transport (xy.trans yz) = comp (P.transport yz) (P.transport xy) :=
  (P.isComposite_transport _).unique (.join (P.isComposite_transport xy)
      (P.isComposite_transport yz))

end Topology.IntervalSubdivision.Transport

/-! ## Embeddings over compacta (auxiliary for finding sparse-event movies on which to cut) -/

set_option backward.isDefEq.respectTransparency false

open Function OAI.Geometry.Manifold.Gluing OAI.Geometry.Skein.FramedFamily
  OAI.Geometry.Skein.TangleCategory OAI.Geometry.Skein Module
variable {n : ℕ} {M : OpenManifold n}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private def Geometry.Manifold.TransverseHeight.SeparatingImmersionOn (M : OpenManifold n)
    (s : Set M.X) (f : M.X → E) :
    Prop :=
  (∀ x, SmoothAt M (.self E rfl) f x) ∧
  ∀ x ∈ s, ImmersionAt M (.self E rfl) f x ∧ ∀ y, f x = f y → x = y

private def Geometry.Manifold.TransverseHeight.HasSeparatingImmersion (M : OpenManifold n)
    (s : Set M.X) :
    Prop :=
  ∃ (N : ℕ) (f : M.X → Geometry.Skein.Euclidean N),
    Geometry.Manifold.TransverseHeight.SeparatingImmersionOn M s f

private theorem Geometry.Manifold.TransverseHeight.SeparatingImmersionOn.hasSeparatingImmersion
    {s : Set M.X} {f : M.X → E}
    (h : Geometry.Manifold.TransverseHeight.SeparatingImmersionOn M s f) :
      Geometry.Manifold.TransverseHeight.HasSeparatingImmersion M s := by
  let L : E ≃L[ℝ] Geometry.Skein.Euclidean (finrank ℝ E) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

  have i x : ImmersionAt (.self E rfl) (.self (Geometry.Skein.Euclidean (finrank ℝ E)) rfl) L x :=
    ⟨Eventually.of_forall fun _ => L.contDiff.contDiffAt.contMDiffAt,
      by rw [d_self,L.fderiv]; exact L.injective⟩
  exact ⟨_, L ∘ f, fun x => (i (f x)).smoothAt.comp (h.1 x),
    fun x m => ⟨(i (f x)).comp (h.2 x m).1, fun y e => (h.2 x m).2 y (L.injective e)⟩⟩

private theorem Geometry.Manifold.TransverseHeight.separatingImmersionOn_pair {s : Set M.X}
    {f : M.X → E} {g : M.X → F}
    (hf : ∀ x, SmoothAt M (.self E rfl) f x)
    (hg : ∀ x, SmoothAt M (.self F rfl) g x)
    (p : ∀ x ∈ s, (ImmersionAt M (.self E rfl) f x ∨ ImmersionAt M (.self F rfl) g x) ∧
      ∀ y, f x = f y → g x = g y → x = y) : Geometry.Manifold.TransverseHeight.HasSeparatingImmersion M s := by
  let r := fun x => (f x, g x)
  have hr x : SmoothAt M (.self (E × F) rfl) r x :=
    ((hf x).and (hg x)).mono fun _ ⟨a, b⟩ => a.prodMk_space b
  refine Geometry.Manifold.TransverseHeight.SeparatingImmersionOn.hasSeparatingImmersion
    ⟨hr, fun x m => ⟨?_, fun y e =>
    (p x m).2 y (congrArg Prod.fst e) (congrArg Prod.snd e)⟩⟩
  rcases (p x m).1 with h|h
  · exact ImmersionAt.of_comp (B := .self (E × F) rfl) (f := r) (C := .self E rfl) (g := Prod.fst) h
      (hr x)
      (Eventually.of_forall fun _ => contDiffAt_fst.contMDiffAt)
  · exact ImmersionAt.of_comp (B := .self (E × F) rfl) (f := r) (C := .self F rfl) (g := Prod.snd) h
      (hr x)
      (Eventually.of_forall fun _ => contDiffAt_snd.contMDiffAt)

variable [T2Space M.X] [SecondCountableTopology M.X]

private theorem Geometry.Manifold.TransverseHeight.hasSeparatingImmersion_of_compact {s : Set M.X}
    (hs : IsCompact s) :
    Geometry.Manifold.TransverseHeight.HasSeparatingImmersion M s := by
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, fun _ => 0, fun _ => smoothAt_const _, fun _ m => m.elim⟩
  · exact fun _ _ i ⟨N, f, h, k⟩ => ⟨N, f, h, fun x m => k x (i m)⟩
  · rintro _ _ ⟨_, _, h, i⟩ ⟨_, _, j, k⟩
    apply Geometry.Manifold.TransverseHeight.separatingImmersionOn_pair h j
    rintro x (m|m)
    · exact ⟨Or.inl (i x m).1, fun y e _ => (i x m).2 y e⟩
    · exact ⟨Or.inr (k x m).1, fun y _ => (k x m).2 y⟩
  intro x _
  have := locallyCompact M
  obtain ⟨c, hx⟩ := M.atlas.exists_euclidean_chart x
  obtain ⟨t, h, C, i⟩ := exists_mem_nhds_isClosed_subset (c.open_source.mem_nhds hx)
  have b y (m : y ∈ t) : LocalDiffeoAt M (TangleCategory.Euclidean n) c y :=
    localDiffeoAt_partialDiffeo (A := M) (B := TangleCategory.Euclidean n) c (i m)
  obtain ⟨f, hf, e⟩ :=
    extend_vec M (E := Geometry.Skein.Euclidean n) (TangleCategory.Euclidean n).atlas.dim C
    (fun y m => (b y m).smoothAt.smoothGermWithin)
  obtain ⟨g, hg, _, r, _⟩ := exists_smooth_separator M C isClosed_empty (disjoint_empty _)
  refine ⟨interior t, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr h),
    Geometry.Manifold.TransverseHeight.separatingImmersionOn_pair (E := Geometry.Skein.Euclidean n) (F := ℝ) hf hg ?_⟩
  intro y my
  have mt := interior_subset my
  have j :=
    (b y mt).immersionAt.congr (e.symm.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp my))
  refine ⟨Or.inl ⟨j.smoothAt, j.inj⟩, ?_⟩
  intro z df dg
  have mz := (r z).mpr (dg.symm.trans ((r y).mp mt))
  exact c.injOn (i mt) (i mz) ((e mt).symm.trans (df.trans (e mz)))

/-- A smooth map to Euclidean space, injective and immersive on the given compact set. -/
theorem Geometry.Manifold.TransverseHeight.exists_injective_immersion_on_compact
    (M : OpenManifold n) [T2Space M.X] [SecondCountableTopology M.X]
    {s : Set M.X} (hs : IsCompact s) :
    ∃ (N : ℕ) (f : M.X → Geometry.Skein.Euclidean N),
      (∀ x, SmoothAt M (.self (Geometry.Skein.Euclidean N) rfl) f x) ∧
      (∀ x ∈ s, Injective (derivAt M (.self (Geometry.Skein.Euclidean N) rfl) f x)) ∧
        InjOn f s := by
  obtain ⟨N, f, h, k⟩ := Geometry.Manifold.TransverseHeight.hasSeparatingImmersion_of_compact hs
  exact ⟨N, f, h, fun x m => (k x m).1.inj, fun x m y _ => (k x m).2 y⟩

end

end OAI
