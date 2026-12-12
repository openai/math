module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepRoutes

/-!
# Short-step itineraries

*Arithmetic estimates* H/K. Compare the path constructions for iterated periods and Schanuel.PathTransport.Itinerary:
dense induction to chain up short steps with arithmetic vertices.
We want an actual chain with internal vertices, adjacent projections distinct.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Set _root_.Topology Metric Filter

variable {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
variable (p : Y → T × ℂ)

variable {p} (hp : IsLocalHomeomorph p)
include hp

private lemma tiny (x : Y) :
    ∃ S ∈ 𝓝 x, ∀ a ∈ S, ∀ b ∈ S, (p a).2 ≠ (p b).2 → Stride p a b := by
  obtain ⟨e, he, rfl⟩ := hp x
  have ha := e.map_source he
  let x0 := (e x).2
  obtain ⟨A, hA, B, hB, h⟩ := mem_nhds_prod_iff.mp (e.open_target.mem_nhds ha)
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp hB
  obtain ⟨S, hS, hs, hx⟩ := mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds he)
    ((hp.continuous.tendsto x) (prod_mem_nhds hA
      (ball_mem_nhds x0 (show 0 < r/33 by positivity)))))
  refine ⟨S, hs.mem_nhds hx, ?_⟩
  intro a h1 b h2 hne
  have hc : Continuous (fun y => (e y).2) := hp.continuous.snd
  filter_upwards [prod_mem_nhds (hs.mem_nhds h1) (hs.mem_nhds h2),
    (isOpen_ne_fun (hc.comp continuous_fst) (hc.comp continuous_snd)).mem_nhds
      (show (e (a, b).1).2 ≠ _ from hne)]
  rintro ⟨i, j⟩ ⟨hi, hj⟩ hij (ht : (e i).1 = (e j).1)
  have hball : MapsTo (Prod.mk (e i).1) (ball (e i).2 (16 * dist (e i).2 (e j).2)) e.target := by
    intro z hz
    apply h
    refine ⟨(hS hi).2.1, hrB ?_⟩
    have h3 : dist (e i).2 x0 < r/33 := (hS hi).2.2
    have h4 : dist (e j).2 x0 < r/33 := (hS hj).2.2
    rw [mem_ball] at hz
    change dist z x0 < r
    linarith [dist_triangle z (e i).2 x0, dist_triangle_right (e i).2 (e j).2 x0]
  refine ⟨hij, e.symm ∘ Prod.mk (e i).1,
    e.continuousOn_symm.comp (by fun_prop) hball, fun z hz => e.right_inv (hball hz),
    e.left_inv (hS hi).1, ?_⟩
  change e.symm ((e i).1, (e j).2) = j
  rw [ht]
  exact e.left_inv (hS hj).1

variable {D : Set ℂ} (hD : Dense D)
include hD

private lemma often (x : Y) (bad₁ bad₂ : ℂ) :
    ∃ᶠ v in 𝓝 x, (p v).1 = (p x).1 ∧ (p v).2 ∈ D ∧ (p v).2 ≠ bad₁ ∧ (p v).2 ≠ bad₂ := by
  rw [frequently_iff]
  intro S hS
  obtain ⟨U, hU, hu, hx⟩ := mem_nhds_iff.mp hS
  have ho : IsOpen {z | ((p x).1, z) ∈ p '' U} :=
    (hp.isOpenMap U hu).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨z, ⟨hz,hzb⟩, v, hv, h⟩ := (hD.sdiff_finite ((finite_singleton bad₂).insert bad₁)).exists_mem_open
    ho ⟨(p x).2, x, hx, rfl⟩
  refine ⟨v, hU hv, ?_⟩
  rw [h]
  exact ⟨rfl, hz, (fun e => hzb (Or.inl e)), (fun e => hzb (Or.inr e))⟩

variable {t : T} {x y : Y}

/-!
Track any prescribed path.

Related: PathTopology dense induction; Scheme Generation;
the short chord argument in the odd zeta formalization; etc.
Instead of induction here, just directly subdivide (to keep
track of perturbed vertices along the path itself).
-/

theorem strides_close (γ : Path x y) (hγ : ∀ s, (p (γ s)).1 = t)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n ≥ 2, ∃ v : Fin (n+1) → Y, v 0 = x ∧ v (Fin.last n) = y ∧
      (∀ i, (p (v i)).1 = t) ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last n → (p (v i)).2 ∈ D) ∧
      (∀ i : Fin n, Stride p (v i.castSucc) (v i.succ)) ∧
      PathMesh (fun s => (p (γ s)).2) ε (fun i => (p (v i)).2) := by
  have cover (z : Y) : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U,
      ((p a).2 ≠ (p b).2 → Stride p a b) ∧ dist (p a).2 (p b).2 < ε := by
    obtain ⟨S,hS,h⟩ := tiny hp z
    obtain ⟨U,hU,o,hz⟩ := mem_nhds_iff.mp (inter_mem hS
      (hp.continuous.snd.continuousAt (ball_mem_nhds _ (half_pos he))))
    refine ⟨U,o,hz,fun a ha b hb => ⟨h _ (hU ha).1 _ (hU hb).1, ?_⟩⟩
    exact (dist_triangle_right _ _ (p z).2).trans_lt ((add_lt_add
      (mem_ball.mp (hU ha).2) (mem_ball.mp (hU hb).2)).trans_eq (add_halves _))
  choose U o hz sm using cover
  obtain ⟨s,s0,mono,⟨m,fin⟩,sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun z => (o z).preimage γ.continuous)
      (fun w _ => mem_iUnion.mpr ⟨_,hz (γ w)⟩)
  choose f hf using sub
  have mono' (i : ℕ) := mono (Nat.le_succ i)
  have left i : γ (s i) ∈ U (f i) := hf i (left_mem_Icc.mpr (mono' i))
  have right i : γ (s (i+1)) ∈ U (f i) := hf i (right_mem_Icc.mpr (mono' i))
  let n := m + 2
  have sL : s n = 1 := fin _ (by dsimp [n]; omega)
  have n2 : 2 ≤ n := by dsimp [n]; omega
  have hop i (a : Y) : ∃ b ∈ U (f i) ∩ U (f (i+1)),
      (p b).1 = t ∧ (p b).2 ∈ D ∧ (p b).2 ≠ (p a).2 ∧ (p b).2 ≠ (p y).2 := by
    have near := inter_mem ((o _).mem_nhds (right i)) ((o _).mem_nhds (left (i+1)))
    have fr := often hp hD (γ (s (i+1))) (p a).2 (p y).2
    rw [hγ] at fr
    obtain ⟨b,p,q⟩ := (fr.and_eventually near).exists
    exact ⟨b,q,p⟩
  choose w hmem ht hd hstep hend using hop
  let v : ℕ → Y := Nat.rec x (fun i a => if i+1 = n then y else w i a)
  have v0 : v 0 = x := rfl
  have vL : v n = y := ite_eq_left rfl
  have vs (i) (h : i+1 ≠ n) : v (i+1) = w i (v i) := ite_eq_right h
  have memL i (h : i < n) : v i ∈ U (f i) := by
    cases i with
    | zero => simpa [s0,v0] using left 0
    | succ i => rw [vs i h.ne]; exact (hmem ..).2
  have memR i : v (i+1) ∈ U (f i) := by
    rcases eq_or_ne (i+1) n with h|h
    · simpa [h,sL,vL] using right i
    · rw [vs i h]; exact (hmem ..).1
  refine ⟨n,n2,(fun i => v i),v0,vL,?_,?_,?_,
    (fun i => s i),s0,sL,fun _ _ le => mono le,?_⟩
  · rintro ⟨(_|i),_⟩
    · simpa [v0] using hγ 0
    · change (p (v (i+1))).1 = _
      rcases eq_or_ne (i+1) n with h|h
      · rw [h,vL]; simpa using hγ 1
      rw [vs _ h]; exact ht ..
  · rintro ⟨(_|i),_⟩ hi h
    · exact (hi rfl).elim
    · change (p (v (i+1))).2 ∈ D
      rw [vs i (fun e => h (Fin.ext e))]
      exact hd ..
  · rintro ⟨i,h⟩
    apply (sm _ _ (memL i h) _ (memR i)).1
    rcases eq_or_ne (i+1) n with e|e
    · rw [e,vL]
      cases i with
      | zero => omega
      | succ i => rw [vs i h.ne]; exact hend _ _
    rw [vs i e]
    exact Ne.symm (hstep _ _)
  · rintro ⟨i,h⟩ t ht
    exact ⟨(sm _ _ (memL i h) _ (hf i ht)).2, (sm _ _ (memR i) _ (hf i ht)).2⟩

theorem strides (j : JoinedIn {a | (p a).1 = t} x y) :
    ∃ n ≥ 2, ∃ v : Fin (n+1) → Y, v 0 = x ∧ v (Fin.last n) = y ∧
      (∀ i, (p (v i)).1 = t) ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last n → (p (v i)).2 ∈ D) ∧
      ∀ i : Fin n, Stride p (v i.castSucc) (v i.succ) := by
  obtain ⟨a, ha⟩ := j
  obtain ⟨n,h,v,z,w,b,d,s,_⟩ := strides_close hp hD a ha zero_lt_one
  exact ⟨n,h,v,z,w,b,d,s⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
