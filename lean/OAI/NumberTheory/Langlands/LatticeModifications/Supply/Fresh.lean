module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Pocket indices and freshness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter

variable {I : Type} {U : UFrame I} {l : I → Lane}
variable {b : I → ℕ} {p : Addr → ℕ} {r r' : I → Set ℕ}
variable {K : I → Kit} {F : Face} {A : I → Tokens}

namespace Pocket

theorem zero : Pocket U l (fun _ => 0) :=
  ⟨id,tendsto_id,Eventually.of_forall fun _ => by simp⟩

theorem mono (u : Pocket U l b) {c} (s : ∀ᶠ i in U.f, c i ≤ b i) : Pocket U l c := by
  obtain ⟨f,t,h⟩ := u
  refine ⟨f,t,?_⟩
  filter_upwards [h,s] with _ a d
  omega

theorem add_const (u : Pocket U l b) (g : Growing U l) (k : ℕ) :
    Pocket U l (fun i => b i + k) := by
  obtain ⟨f,t,h⟩ := u
  refine ⟨fun n => f n - k,tendsto_atTop.mpr fun x =>
    (t.eventually (eventually_ge_atTop (x+k))).mono fun n hn => by
      change x ≤ f n-k; omega,?_⟩
  filter_upwards [h,g.eventually (t.eventually (eventually_ge_atTop k))] with _ a d
  omega

theorem const (g : Growing U l) (k : ℕ) : Pocket U l (fun _ => k) := by
  simpa using zero.add_const g k

theorem le (u : Pocket U l b) : ∀ᶠ i in U.f, b i ≤ (l i).n := by
  obtain ⟨_,_,h⟩ := u
  exact h.mono fun _ h => by omega

theorem lt (u : Pocket U l b) (g : Growing U l) :
    ∀ᶠ i in U.f, b i < (l i).n :=
  (u.add_const g 1).le

theorem buffered (u : Pocket U l b)
    (eqs : ∀ᶠ i in U.f, ∀ t ∈ A i, t.addr.n = (l i).n ∧ p t.addr ≤ b i) :
    Buffered U p A := by
  obtain ⟨f,t,h⟩ := u
  refine ⟨f,t,?_⟩
  filter_upwards [h,eqs] with i h e t tA
  obtain ⟨e,s⟩ := e _ tA
  rw [e]; omega

end Pocket

theorem Buffered.high (u : Buffered U p A)
    (early : ∀ᶠ i in U.f, ∀ t ∈ A i, t.addr.n ≤ (l i).n) :
    Pocket U l (fun i => (A i).sup (fun t => p t.addr)) := by
  obtain ⟨f,h,w⟩ := u
  let ok (N k : ℕ) := ∀ n ≤ N, n + k ≤ N + f n
  classical
  let g N := Nat.findGreatest (ok N) N
  refine ⟨g,tendsto_atTop.mpr fun k => ?_,?_⟩
  · obtain ⟨m,a⟩ := eventually_atTop.mp (h.eventually (eventually_ge_atTop k))
    filter_upwards [eventually_ge_atTop (m+k)] with N hN
    refine Nat.le_findGreatest (by omega) (fun n hn => ?_)
    by_cases v : m ≤ n
    · have := a n v; omega
    · omega
  · filter_upwards [w,early] with i wi ei
    have le : g (l i).n ≤ (l i).n := Nat.findGreatest_le _
    have fwd : ok (l i).n (g (l i).n) :=
      Nat.findGreatest_spec (Nat.zero_le _) (by intro n hn; omega)
    have : (A i).sup (fun t => p t.addr) ≤ (l i).n - g (l i).n := Finset.sup_le fun t tA => by
      have := wi t tA
      have := fwd _ (ei _ tA)
      omega
    omega

/-- Next batch after an inventory. -/
def Tokens.nextBatch (A : Tokens) : ℕ :=
  A.sup (fun t => t.addr.batch) + 1

theorem Tokens.lt_nextBatch {A : Tokens} {t} (h : t ∈ A) : t.addr.batch < A.nextBatch :=
  Nat.lt_succ_of_le (Finset.le_sup (f:=fun t : Token => t.addr.batch) h)

namespace Leading

theorem all_early (h : Leading U K F l)
    (w : ∀ᶠ i in U.f, A i ⊆ (K i).tokens) :
    ∀ᶠ i in U.f, ∀ t ∈ A i, t.addr.n ≤ (l i).n :=
  w.mp (h.2.mono fun _ h w _ t => h.le _ (w t))

theorem nextBatch (h : Leading U K F l) (a : BatchSpare U A)
    (w : ∀ᶠ i in U.f, A i ⊆ (K i).tokens) :
    Pocket U l (fun i => (A i).nextBatch) :=
  (a.high (h.all_early w)).add_const h.1 1

end Leading

theorem HasRole.enlarge (h : HasRole U r) (s : ∀ᶠ i in U.f, r i ⊆ r' i) : HasRole U r' := by
  obtain ⟨j,h⟩ := h
  exact ⟨j,h.mp (s.mono fun _ s t => s t)⟩

theorem HasRole.supply (h : HasRole U r) (g : Growing U l) :
    ∃ j, Pocket U l j ∧ ∀ᶠ i in U.f, j i ∈ r i := by
  obtain ⟨j,h⟩ := h
  exact ⟨_,Pocket.const g j,h⟩

namespace ManyRoles

theorem enlarge (h : ManyRoles U r) (s : ∀ᶠ i in U.f, r i ⊆ r' i) : ManyRoles U r' := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,?_⟩
  filter_upwards [h,s] with _ h s n
  obtain ⟨_,t,v⟩ := h n
  exact ⟨_,s t,v⟩

theorem univ : ManyRoles U (fun _ => Set.univ) :=
  ⟨0,Eventually.of_forall fun _ n => ⟨n,trivial,le_rfl,le_rfl⟩⟩

theorem mod {c d : ℕ} (h : c < d) : ManyRoles U (fun _ => {n | n%d=c}) := by
  refine ⟨d+d,Eventually.of_forall fun _ n => ⟨c+d*(n/d+1),?_,?_⟩⟩
  · show _%d=_
    simp [Nat.mod_eq_of_lt h]
  · have := Nat.mod_lt n (show 0 < d by omega)
    have := Nat.mod_add_div n d
    rw [Nat.mul_add]
    omega

theorem has (h : ManyRoles U r) : HasRole U r := by
  obtain ⟨k,h⟩ := h
  by_contra! w
  have away : ∀ᶠ i in U.f, ∀ j ∈ Finset.range (k+1), j ∉ r i :=
    (eventually_all_finset _).mpr fun _ _ => Ultrafilter.eventually_not.mpr fun e => w ⟨_,e⟩
  obtain ⟨_,h,a⟩ := (h.and away).exists
  obtain ⟨j,t,-,v⟩ := h 0
  exact a j (Finset.mem_range.mpr (by omega)) t

theorem erase (h : ManyRoles U r) (c : I → ℕ) :
    ManyRoles U (fun i => r i \ {c i}) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+1+k,h.mono fun i hi n => ?_⟩
  obtain ⟨m,t,v,w⟩ := hi n
  by_cases e : m=c i
  · obtain ⟨j,s,u,x⟩ := hi (n+k+1)
    exact ⟨_,⟨s,show j≠c i by omega⟩,by omega⟩
  · exact ⟨_,⟨t,e⟩,v,by omega⟩

theorem after (h : ManyRoles U r) (g : Growing U l)
    (u : RoleSpare U A) (early : ∀ᶠ i in U.f, ∀ t ∈ A i, t.addr.n ≤ (l i).n) :
    ∃ j, Pocket U l j ∧ (∀ᶠ i in U.f, j i ∈ r i) ∧
      ∀ᶠ i in U.f, ∀ t ∈ A i, t.addr.role < j i := by
  let b i := (A i).sup (fun t => t.addr.role) + 1
  have bp : Pocket U l b := (u.high early).add_const g 1
  obtain ⟨k,h⟩ := h
  obtain ⟨j,w⟩ := U.eventually_exists.mp (h.mono fun i hi => hi (b i))
  exact ⟨j,(bp.add_const g k).mono (w.mono fun _ h => h.2.2),w.mono fun _ h => h.1,
    w.mono fun _ h _ t => lt_of_lt_of_le
      (Nat.lt_succ_of_le (Finset.le_sup (f:=fun t : Token => t.addr.role) t)) h.2.1⟩

end ManyRoles
end OAI.NumberTheory.Langlands.LatticeModifications.Supply
