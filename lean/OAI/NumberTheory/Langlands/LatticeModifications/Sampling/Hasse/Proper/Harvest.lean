module

public import OAI.NumberTheory.Langlands.AG.GD.Pixel.Narrow
public import OAI.NumberTheory.Langlands.AG.Cup.API

/-!
# Cost of the harvested cycle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Proper
open AG Space GD _root_.CategoryTheory Pixel

variable {k : Type} [Field k] {X : Space k} {G : GD X}
         {s : Pixel G} {r : ℕ} {H : Hasse s r} {n : ℤ} (h : H.Proper n)
         {i : ℕ}

section
include h

lemma step_le (i : ℕ) : H.step (i+1) ≤ H.step i := h.anti (by omega)

lemma dim_step (hi : i ≤ r) : DimLE (H.step i).space (n + r - i) := h.dim ⟨i, by omega⟩

lemma dim_last : DimLE (H.step r).space n := by simpa using h.dim_step le_rfl

lemma vanishing [ChartedAPI k] (hx : Charted X) (hi : i ≤ r) :
    (H.cut ⟨i,by omega⟩).zeros = Set.range (ptMap (narrow (h.step_le i))) := by
  rw [range_narrow hx]
  exact (h.zero ⟨i, by omega⟩).symm

end
variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
         (z : ECy s.space (n + r))

def castCycle {s t : Pixel G} {m n : ℤ} (h : s = t) (e : m = n) (z : ECy s.space m) :
    ECy t.space n := h ▸ e ▸ z

def gather : ∀ (i : ℕ), i ≤ r → ∀ m : ℤ, m = n + r - i → ECy (H.step i).space m
  | 0, _, m, e => castCycle h.start.symm (by omega) z
  | i+1, hi, m, _ =>
    ECy.cap (eulerAt (H.cut ⟨i,by omega⟩).s (narrow (h.step_le i))) m
      (gather i (by omega) _ rfl)

def harvest : ECy (H.step r).space n := h.gather z r le_rfl n (by omega)

/-- Inductively proving a predicate along the harvest sequence. -/
lemma harvest_induction
    (P : (i : ℕ) → (t : Pixel G) → t ≤ s → (m : ℤ) → ECy t.space m → Prop)
    (start : P 0 s le_rfl _ z)
    (step : ∀ i (hi : i < r) (y : ECy (H.step i).space (n + r - i)),
      P i _ (H.sub i) _ y →
      ∀ m, m = n + r - (i + 1 : ℕ) →
        P (i+1) _ (H.sub (i+1)) m
          (ECy.cap (eulerAt (H.cut ⟨i,by omega⟩).s (narrow (h.step_le i))) m y)) :
    P r _ (H.sub r) n (h.harvest z) := by
  suffices ∀ (i : ℕ) (hi : i ≤ r) m e,
      P i _ (H.sub i) m (h.gather z i hi m e) from this r le_rfl _ _
  intro i
  induction i with
  | zero =>
    intro _ m e
    rw [gather]
    suffices ∀ t (ht : s = t) m (e : n+r = m), P 0 t ht.ge m (castCycle ht e z) from this ..
    rintro _ rfl _ rfl
    exact start
  | succ i ih =>
    intro hi m e
    rw [gather]
    exact step i hi _ (ih ..) m e

variable [ChartedAPI k] {O : Space k} {J : GD O} {f : X ⟶ O}

/-- Cost formula. -/
lemma harvest_cup {v : Cup.Values O} (hv : Cup.Cuts J v v) (hx : Charted X) (ha : G.Airy)
    (st : Cup.Stage J s.gd (s.inc ≫ f)) (hp : H.line ∈ Cup.port _) :
    v.app s.gd (s.inc ≫ f) (List.replicate r H.line) z =
      H.q ^ r * v.app (H.step r).gd ((H.step r).inc ≫ f) [] (h.harvest z) := by
  let cost := v.app s.gd (s.inc ≫ f) (List.replicate r H.line) z
  let P := fun i (t : Pixel G) (e : t ≤ s) m (y : ECy t.space m) =>
    cost = H.q ^ (i : ℕ) * v.app t.gd (t.inc ≫ f)
      (List.replicate (r-i) (linePull (down e) H.line)) y
  suffices P r _ (H.sub r) n (h.harvest z) by simpa [P]
  refine h.harvest_induction z P ?_ ?_
  · simp [P, cost, linePull_refl]
  intro i hi y ih m em
  let D := H.cut ⟨i, by omega⟩
  let L := linePull (down (H.sub i)) H.line
  have e : L = H.q • D.cl := (H.cut_line ⟨i, by omega⟩).symm
  have lp : L ∈ Cup.port _ := Cup.port_pull hp _
  have dp : D.cl ∈ Cup.port _ :=
    ((Cup.port _).smul_mem_iff h.pos.ne').mp (e ▸ lp)
  have dm := h.dim_step (show i+1 ≤ r from hi)
  rw [← em] at dm
  have st' : Cup.Stage J (H.step i).gd ((H.step i).inc ≫ f) :=
    (stage_narrow hx ha (H.sub i)).comp st
  have cut := hv.cut st' (h.dim_step hi.le) ((H.step _).space_charted hx) dm (by omega)
    (closed_narrow hx (h.step_le i)) (down _) (cart_down hx ha _)
    D (h.vanishing hx hi.le).subset dp
    (ls := List.replicate (r-(i+1)) L)
    (List.forall_mem_replicate.mpr (Or.inr lp)) y
  rw [List.map_replicate, show linePull (down (h.step_le i)) L = _ from
    (linePull_trans _ (down (H.sub i)) H.line).symm, down_trans] at cut
  change cost = _ * v.app _ _ (List.replicate (r-i) L) y at ih
  rw [show r-i = (r-(i+1))+1 by omega, List.replicate_succ,
    show L :: _ = (H.q • D.cl) :: List.replicate (r-(i+1)) L from congrArg (· :: _) e,
    v.smul, cut, smul_eq_mul, ← mul_assoc, ← pow_succ] at ih
  exact ih

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Proper
