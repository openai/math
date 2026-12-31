module

public import OAI.NumberTheory.Langlands.Harmonic.UBlock
import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct.BoundAverage

/-!
# Paper 3: both radicals on quotient invariants, with arbitrary coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena HeckeLFunctions RAct

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
  {Γ : Type} [Group Γ] {n : ℕ} (s : Routine K Γ n)

open PTensor

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  (r : RAct Γ E) (b : RAct Γ F)

namespace Routine
omit [TopologicalSpace K]

/-- On the first side: the annihilator within the bounded coefficient part,
for the pair of complementary multidegrees. -/
def deadV (ev : F → E →L[ℂ] ℂ) (a : Row n) : Submodule ℂ E where
  carrier := {u | u ∈ s.hearth a r ∧ ∀ v ∈ s.hearth (flip a) b, ev v u = 0}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' h k := ⟨Submodule.add_mem _ h.1 k.1,
    fun v hv => by rw [map_add,h.2 v hv,k.2 v hv,zero_add]⟩
  smul_mem' z _ h := ⟨Submodule.smul_mem _ z h.1, fun v hv => by rw [map_smul,h.2 v hv,smul_zero]⟩

end Routine

/-- The direct sum over multidegrees, with coefficients restricted to the
displayed annihilator (eq:radical). Membership tested via sector projections.
One additionally restricts to invariant vectors and to total degree d. -/
def Faded (ev : F → E →L[ℂ] ℂ) (x : H.RE E n) :=
  ∀ a, H.sectorE a x ∈ H.woven a (s.deadV r b ev a)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
private lemma faded_iff (h : H.TightForms) (ev : F → E →L[ℂ] ℂ)
    {x} (hx : x ∈ H.invar s.sub r) :
    H.Faded s r b ev x ↔
      ∀ a, ∀ v ∈ s.hearth (flip a) b, H.sector a (leftSlice (ev v) x) = 0 := by
  constructor
  · intro hf a v hv
    rw [← leftSlice_sectorE]
    exact H.woven_leftSlice_zero _ (fun _ (hu : _ ∈ s.deadV r b ev a) => hu.2 _ hv) (hf a)
  · let := FiniteDimensional.complete ℂ E
    intro hf a
    refine H.woven_sectorE x a _ (fun l => ⟨H.rightSlice_sectorE s h hx a l, ?_⟩)
    intro v hv
    rw [slice_commute,leftSlice_sectorE,hf a v hv,map_zero]

private lemma average_partner (h : H.TightForms)
    (f : H.RE F n →L[ℂ] ℂ)
    (hf : ∀ g y, f (H.pullRE (s.sub g) (b g) y) = f y)
    {d y} (hy : (H.grE F n).Homog d y) (hy' : y ∈ (b.tensor (H.action s)).zone) :
    ∃ z ∈ H.invarPiece s.sub b d, f z = f y := by
  obtain ⟨p,hp,_,k⟩ := (H.action_tame s h b).1.project
  let q := (H.grE F n).proj d
  have hk := k (f.comp q) (by
    intro g z
    change f (q (H.pullRE (s.sub g) (b g) z)) = _
    rw [(H.pullRE_pres ..).proj,hf]; rfl) y hy'
  simp only [ContinuousLinearMap.comp_apply,q,hy.proj_self] at hk
  exact ⟨_, CGrade.proj_fixedPiece _ _ (fun _ => H.pullRE_pres ..) (hp y) _, hk⟩

variable {d : ℤ}

private def dp (backwards : Bool) (x y : H.R n) : ℂ :=
  if backwards then H.integrate n (y*x) else H.integrate n (x*y)

private lemma dp_adj (o : Bool) (a : Row n) (x y) :
    H.dp o (H.sector a x) y = H.dp o x (H.sector (flip a) y) := by
  unfold dp
  split
  · rw [H.sector_adj,flip_flip]
  · rw [H.sector_adj]

private lemma radical_iff (h : H.TightForms) (ev : F → E →L[ℂ] ℂ)
    {x} (hx : x ∈ H.invarPiece s.sub r d)
    (f : H.RE F n →L[ℂ] ℂ)
    (hf : ∀ g y, f (H.pullRE (s.sub g) (b g) y) = f y)
    (o : Bool)
    (ft : ∀ v y, f (v ⊗πₜ[ℂ] y) = H.dp o (leftSlice (ev v) x) y) :
    (∀ y ∈ H.invarPiece s.sub b (2*n-d), f y = 0) ↔ H.Faded s r b ev x := by
  rw [H.faded_iff s r b h ev hx.2]
  constructor
  · intro hf0 a v hv
    by_contra hne
    have hx' := H.sector_pres a (CGrade.pres_leftSlice (ev v) hx.1)
    obtain ⟨_,_,_,p⟩ := H.polarized n
    obtain ⟨y,hy,left,right⟩ := (p _ fun _ => zero_lt_one).1.nondeg hx' hne
    obtain ⟨z,hz,k⟩ := H.average_partner s b h f hf ((H.sector_pres (flip a) hy).twist v)
      (H.sector_tmul_zone s h hv y)
    rw [hf0 z hz,ft,← H.dp_adj] at k
    cases o
    · exact left k.symm
    · exact right k.symm
  · intro hx' y hy
    rw [← H.sectorE_sum y,map_sum]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    refine H.woven_le a _ f.ker ?_ (H.sectorE_woven s h hy.2 a)
    intro v hv z
    change f _ = 0
    have k := H.dp_adj o (flip a) (leftSlice (ev v) x) z
    rw [flip_flip,hx' _ v (by rwa [flip_flip])] at k
    rw [ft,← k]
    simp [dp]

/-- Left radical in arbitrary degree with arbitrary finite-dimensional coefficient.
See `sectorE_fixed` for normalized sector invariance, `sectorE_sum` for decomposition;
`gauged_complementary` identifies the action entering `hearth` on the other side.
`hearth` uses the bounded zone; this is exactly the maximal unitarizable
subrepresentation (`RAct.unitary_zone`, separate module). -/
theorem left_radical (h : H.TightForms)
    {x} (hx : x ∈ H.invarPiece s.sub r d) :
    (∀ y ∈ H.invarPiece s.sub (s.complementary r) (2*n-d), H.pairing n x y = 0) ↔
      H.Faded s r (s.complementary r) id x := by
  refine H.radical_iff s _ _ h _ hx (H.pairing n x) ?_ false (H.pairing_left x)
  intro g y
  simpa only [hx.2 g] using H.pairing_pull s r g x y

/-- Right radical. -/
theorem right_radical (h : H.TightForms)
    {y} (hy : y ∈ H.invarPiece s.sub (s.complementary r) d) :
    (∀ x ∈ H.invarPiece s.sub r (2*n-d), H.pairing n x y = 0) ↔
      H.Faded s (s.complementary r) r (ContinuousLinearMap.apply ℂ ℂ) y := by
  refine H.radical_iff s _ _ h _ hy ((H.pairing n).flip y) ?_ true
    (fun v x => H.pairing_right v x y)
  intro g x
  simpa only [hy.2 g,ContinuousLinearMap.flip_apply] using H.pairing_pull s r g x y

end OAI.NumberTheory.Langlands.Harmonic
