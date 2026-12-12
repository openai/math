module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitInsertion

/-!
# Exact representatives at a specified stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.WireLimit

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel Topology

variable {ι : Type} {R : ι → Type 1} [∀ i, GateSystem (R i)] [∀ i, Coherent (R i)]
variable (D : WireLimit R) [∀ i, Nice (D.X i)]
variable {A B : Reel D.Reg}

def RepresentsStage (m : ℕ) (x : ∀ i, D.X i ((A.obj m).obj i)) (p : Rep D.Lake A) : Prop :=
  ∃ (a : A.birth ≤ m) (l : D.Lake (A.obj m)), D.Lim x l ∧ put a l = p

variable {D} {m n : ℕ} {x y : ∀ i, D.X i ((A.obj m).obj i)} {p q : Rep D.Lake A}

lemma Lim.portray {l : D.Lake (A.obj m)} (h : D.Lim x l) (a : A.birth ≤ m) :
    D.RepresentsStage m x (put a l) := ⟨a,l,h,rfl⟩

lemma portray_exists (a : A.birth ≤ m) (h : D.Bounded (A.obj m) x) :
    ∃ p : Rep D.Lake A, D.RepresentsStage m x p :=
  ⟨_, h.lim_pt.portray a⟩

lemma RepresentsStage.congr (h : D.RepresentsStage m x p)
    (e : ∀ᶠ i in (D.U : Filter ι), x i = y i) :
    D.RepresentsStage m y p := by
  obtain ⟨a,l,t,rfl⟩ := h
  exact (t.congr e).portray a

lemma RepresentsStage.dist (h : D.RepresentsStage m x p) (k : D.RepresentsStage m y q) :
    Tendsto (fun i => shrink m * D.c i * dist (x i) (y i)) D.U (𝓝 (dist p q)) := by
  obtain ⟨a,l,t,rfl⟩ := h
  obtain ⟨_,l',t',rfl⟩ := k
  rw [dist_put]
  exact ((t.dist t').const_mul _).congr fun _ => (mul_assoc ..).symm

lemma RepresentsStage.unique (h : D.RepresentsStage m x p) (k : D.RepresentsStage m x q) : p = q := by
  obtain ⟨a,l,t,rfl⟩ := h
  obtain ⟨_,l',t',rfl⟩ := k
  rw [t.unique t']

lemma RepresentsStage.pack (h : D.RepresentsStage m x p) {y : ∀ i, D.X i ((B.obj m).obj i)}
    {q : Rep D.Lake B} (k : D.RepresentsStage m y q) :
    D.RepresentsStage m (fun i => x i ⊠ y i) (p ⊠ q) := by
  obtain ⟨a,l,t,rfl⟩ := h
  obtain ⟨b,l',t',rfl⟩ := k
  rw [← put_pack]
  exact (t.pack t').portray _

lemma RepresentsStage.perform (h : D.RepresentsStage m x p)
    (a : A.birth ≤ m) (b : B.birth ≤ n) (g : A.obj m ⇝ B.obj n) :
    D.RepresentsStage n (fun i => run (g.g i) (x i)) (perform a b g p) := by
  obtain ⟨_,l,t,rfl⟩ := h
  rw [perform_put]
  exact (t.run g).portray _

lemma RepresentsStage.run (h : D.RepresentsStage m x p) (g : A ⇝ B) (b : B.birth ≤ m)
    (s : ∀ n, m ≤ n → Square (g.g n) (g.g (n+1))) :
    D.RepresentsStage m (fun i => run ((g.g m).g i) (x i)) (run g p) := by
  obtain ⟨a,l,t,rfl⟩ := h
  rw [← put_run g a b s]
  exact (t.run _).portray _

lemma RepresentsStage.emit {x : ∀ i, D.X i (((A ◇ A).obj m).obj i)}
    {p : Rep D.Lake (A ◇ A)} (h : D.RepresentsStage m x p) (a : A.birth ≤ m) :
    D.RepresentsStage (m+1) (fun i => Wiring.run ((A.next a).g i) (x i)) (emit a p) := by
  rw [emit_apply]
  exact h.perform ..

lemma RepresentsStage.tick (h : D.RepresentsStage m x p) (a : A.birth ≤ m) :
    D.RepresentsStage (m+1) (fun i => Wiring.run ((A.next a).g i) (x i ⊠ x i)) p := by
  obtain ⟨_,l,t,rfl⟩ := h
  rw [← put_tick]
  exact ((t.pack t).run _).portray _

open scoped unitInterval in
lemma RepresentsStage.chord [∀ i A, Space (D.X i A)]
    (h : D.RepresentsStage m x p) (k : D.RepresentsStage m y q)
    {s : ι → I} {t : I} (ht : Tendsto s D.U (𝓝 t)) :
    D.RepresentsStage m (fun i => chord (x i) (y i) (s i)) (chord p q t) := by
  obtain ⟨a,l,u,rfl⟩ := h
  obtain ⟨_,l',u',rfl⟩ := k
  rw [← put_chord]
  exact (u.chord u' ht).portray _

end OAI.NumberTheory.Transcendence.PeriodBounds.WireLimit
