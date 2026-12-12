module

public import OAI.NumberTheory.Transcendence.Exponential.RR.KLocal
public import OAI.NumberTheory.Transcendence.Exponential.RR.KField
import OAI.NumberTheory.Transcendence.Curves.RCost.SplitMap

/-!
# Sheet kernel: proof
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves


open Real Arith

def Bound (f : ℝ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ x, 2 ≤ x → |f x| ≤ x^N

lemma Bound.fixed (c : ℝ) : Bound (fun _ => c) := by
  obtain ⟨N,le⟩ := pow_unbounded_of_one_lt |c| (show (1:ℝ)<2 by norm_num)
  exact ⟨N, fun x hx => le.le.trans (by gcongr)⟩

lemma Bound.id : Bound (fun x => x) :=
  ⟨1,fun x hx => by rw [abs_of_pos (by positivity), pow_one]⟩

variable {f g : ℝ → ℝ}

lemma Bound.add (h : Bound f) (h' : Bound g) : Bound (fun x => f x + g x) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨n,h'⟩ := h'
  refine ⟨max m n+1,fun x hx => (abs_add_le ..).trans
    ((add_le_add (h x hx) (h' x hx)).trans ?_)⟩
  calc
    _ ≤ x ^ max m n + x ^ max m n := by gcongr <;> grind
    _ ≤ _ := by rw [← two_mul,pow_succ']; gcongr

lemma Bound.mul (h : Bound f) (h' : Bound g) : Bound (fun x => f x * g x) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨n,h'⟩ := h'
  refine ⟨m+n,fun x hx => ?_⟩
  rw [pow_add,abs_mul]
  exact mul_le_mul (h x hx) (h' x hx) (abs_nonneg _) (by positivity)


lemma Bound.pow (h : Bound f) (n : ℕ) : Bound (fun x => f x ^ n) := by
  obtain ⟨m,h⟩ := h
  refine ⟨m*n,fun x hx => ?_⟩
  rw [pow_mul,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) _

variable {k : Type} [Field k] {L : Line k} [NumberField k] [Algebra k qbar]

omit [NumberField k] in
lemma best (a : k) (n : ℕ) (Y : Cover L) :
    ∃ d : Draft Y, ∀ R : ℝ, 0 ≤ R → (∃ d : Draft Y, Sound a n d R) →
      Sound a n d (R+1) := by
  classical
  let P (m : ℕ) := ∃ d : Draft Y, Sound a n d m
  by_cases h : ∃ m, P m
  · obtain ⟨d,hd⟩ := Nat.find_spec h
    refine ⟨d,fun R hR ⟨e,he⟩ => hd.mono ?_⟩
    exact (Nat.cast_le.mpr (Nat.find_min' h ⟨e,he.mono (Nat.le_ceil _)⟩)).trans
      (Nat.ceil_lt_add_one hR).le
  · refine ⟨{ I := Unit, f := 0, g := 0, D := 0 },fun _ _ ⟨d,hd⟩ =>
      False.elim (h ⟨_,d,hd.mono (Nat.le_ceil _)⟩)⟩


def basePrice (r : ℕ) (x : ℝ) := 4 + (r + 2*x)*x

lemma base_estimate {Y T : Cover L} (h : Closure Y T)
    (pos : 0 < Y.deg) (hc : Cohesive (Y.tensor qbar)) {r : ℕ}
    (hr : Rich (Y.tensor qbar) r) :
    log (T.deg + T.deg + 2) ≤ basePrice r (2 + log Y.deg) := by
  obtain ⟨n,hn,hn'⟩ := h.degree pos hc hr
  have hn'' := log_le_log (by positivity)
    (show (2:ℝ)^n ≤ Y.deg by exact_mod_cast hn)
  rw [log_pow] at hn''
  have t : 1 ≤ (T.deg:ℝ) := by exact_mod_cast h.pos
  calc
    _ ≤ log (4 * (Y.deg:ℝ) ^ (r+n)) := by
      gcongr
      linarith [show (T.deg:ℝ) ≤ (Y.deg:ℝ) ^ (r+n) by exact_mod_cast hn']
    _ ≤ _ := by
      have := log_nonneg (show 1 ≤ (Y.deg:ℝ) by exact_mod_cast pos)
      rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_add,basePrice]
      gcongr
      · exact log_le_self (by norm_num)
      · nlinarith [one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
      · linarith


lemma Bound.max (h : Bound f) (h' : Bound g) : Bound (fun x => max (f x) (g x)) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨n,h'⟩ := h'
  refine ⟨Max.max m n,fun x hx => ?_⟩
  beta_reduce
  rcases max_choice (f x) (g x) with eq|eq <;> rw [eq]
  · exact (h x hx).trans (by gcongr <;> grind)
  · exact (h' x hx).trans (by gcongr <;> grind)

def width (M : Line qbar) := (M.d.natDegree + 1) + (M.d.natDegree + 1)

set_option maxHeartbeats 1000000 in
public theorem Smart.assemblyStep [Cover.WindowKit] [Cover.SpectralKit] [Cover.LiftKit]
    [Gauge.MinkowskiLaws.{0,0}] [RCost.DetCost] : Smart := by
  refine ⟨⟨fun {k} _ _ _ L a Y =>
    let w := width (L.map (algebraMap k qbar))
    (best a (w+w) Y).choose.seed a⟩,?_⟩
  intro K _ _ _ L a b ha hb r
  classical
  let i := algebraMap K qbar
  let M := L.map i
  have ok (c) (hc : c ∈ ({a,b} : Set K)) : L.d.eval₂ i (i c) ≠ 0 := by
    rw [Polynomial.eval₂_at_apply,map_ne_zero_iff _ i.injective]
    rcases hc with rfl|rfl <;> assumption
  have ok' c (hc : c ∈ ({a,b} : Set K)) : M.d.eval (i c) ≠ 0 := by
    simpa only [M,Line.map,Polynomial.eval_map] using ok c hc
  obtain ⟨fc,fc1,field⟩ := fields ha hb
  obtain ⟨dc,dc1,det⟩ := RCost.DetCost.spec M (i a) (ok' _ (by simp))
  obtain ⟨wc,wc1,window⟩ := Cover.WindowKit.family M {i a,i b}
  let w := width M
  let D := M.d.natDegree + 1
  let n := w+w

  -- Prices as functions of x := 2 + log(Y.deg).
  let G := basePrice r
  let F x := 3 * (fc + 2 * G x)^2
  let R x := max (max 1024 (↑(8*D) : ℝ)) (max (dc * G x) (F x))
  let S x := max x (G x) + (R x)^8
  have total : Bound (fun x => max (F x) (price K n (S x + 1) (wc * G x))) := by
    have hg : Bound G := (Bound.fixed 4).add
      (((Bound.fixed r).add ((Bound.fixed 2).mul Bound.id)).mul Bound.id)
    have hf : Bound F := (Bound.fixed 3).mul
      (((Bound.fixed _).add ((Bound.fixed _).mul hg)).pow _)
    have hr : Bound R := (Bound.fixed _).max (((Bound.fixed _).mul hg).max hf)
    have hs := ((Bound.id.max hg).add (hr.pow 8)).add (Bound.fixed 1)
    exact hf.max ((Bound.fixed _).mul (((((Bound.fixed _).mul ((Bound.fixed _).mul hg)).add
      (((Bound.fixed _).mul hs).add (hs.add (Bound.fixed _)))).mul
        (Bound.fixed _)).add (Bound.fixed _)))

  obtain ⟨N,hN⟩ := total
  refine ⟨N,?_⟩
  intro Y hc hr rational B high
  have pos : 0 < Y.deg := by
    suffices ∀ c ∈ ({a,b} : Set K), Y.Fiber (.id K) c → 0 < Y.deg by
      exact rational.elim (fun ⟨y⟩ => this a (by simp) y) (fun ⟨y⟩ => this b (by simp) y)
    intro c hc y
    rw [← Y.card_fiber (ok c hc)]
    exact Fintype.card_pos_iff.mpr ⟨Y.pushFiber i y⟩

  let x := 2 + log Y.deg
  have hx : 2 ≤ x := le_add_of_nonneg_right (log_nonneg (by exact_mod_cast pos))
  obtain ⟨fieldHigh,budgetHigh⟩ := max_le_iff.mp ((le_abs_self _).trans ((hN x hx).trans high))

  obtain ⟨T,h⟩ := exists_closure Y
  have g := base_estimate h pos hc hr
  have tpos : 1 ≤ (T.deg:ℝ) := by exact_mod_cast h.pos
  have tlog := log_nonneg tpos
  have t1 : log T.deg ≤ G x := le_trans (log_le_log (by positivity) (by linarith)) g
  obtain ⟨E,ys,ts,sub⟩ := field h pos hc rational
  have bd e he : FieldBound e (F x) := (sub e he).mono (by unfold F; gcongr)

  refine ⟨⟨E.toSubfield, E.algebraMap_mem, ys, fun e he => (bd e he).mono fieldHigh⟩, ?_⟩
  let u := T.tensorChange qbar
  have reg := h.regular.change u
  have fieldCost := (bd _ le_rfl).mono (show F x ≤ R x from le_max_of_le_right (le_max_right ..))
  obtain ⟨ne,ed,erd⟩ := fieldCost
  let : NumberField E := ne
  have dpay : dc * G x ≤ R x := le_max_of_le_right (le_max_left ..)
  have rbase : 1024 ≤ R x := le_max_of_le_left (le_max_left ..)
  have t2 : log (T.deg+2) ≤ G x := (log_le_log (by positivity) (by linarith only [tpos])).trans g

  have pair : Pairing T a n ((R x)^8) := by
    refine pairing u h.cohesive h.rich (by rw [u.deg]; exact h.pos)
      (ok' _ (by simp)) rbase ?_ E ed erd (ts _ (by simp))
      (le_max_of_le_left (le_max_right ..)) ?_
    · rw [u.deg]
      exact le_trans ((log_le_log (by positivity) (by linarith only)).trans t2)
        ((le_mul_of_one_le_left (tlog.trans t1) dc1).trans dpay)
    · refine (det _ _ reg.1 reg w (by unfold w width; omega)
        (by unfold w width; omega) (n+1) (by unfold n; omega)
        (by unfold n w width; omega)).trans ?_
      rw [u.deg,mul_comm dc,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left g (by positivity)).trans dpay) (by positivity)

  have spos : 0 ≤ S x := by unfold S; positivity
  have seed := (best a n Y).choose_spec _ spos
    (draft (ok _ (by simp)) pos h
      (add_le_add_left (le_max_of_le_left (show log Y.deg ≤ x by unfold x; linarith only)) _)
      (add_le_add_left (le_max_of_le_right t1) _) pair)

  obtain ⟨s,hs,_,win⟩ := window T.deg
  refine packet pos.ne' hc ?_ seed (by positivity) ?_
    (hs.mono (mul_le_mul_of_nonneg_left t2 (by positivity))) ?_ budgetHigh
  · intro c hc
    exact Fintype.card_pos_iff.mp (show 0 < Fintype.card (Y.Fiber i (i c)) by
      rwa [Y.card_fiber (ok c hc)])
  · have eq : M.d.natDegree = L.d.natDegree := Polynomial.natDegree_map i
    unfold n w width twist
    omega
  · have bud := (h.split.change (Y.tensorChange qbar) u).budget reg
    rw [u.deg] at bud
    exact fun c hc => win _ (by rcases hc with rfl|rfl <;> simp) (ok' _ hc) bud

public theorem Kit.assemblyStep [Cover.DiskKit] (h : Smart) : Kit where
  spec L a b ha hb r := by
    obtain ⟨_,hs⟩ := h
    obtain ⟨C,hC⟩ := hs L a b ha hb r
    refine ⟨C,fun Y h1 h2 h3 B h4 => ?_⟩
    obtain ⟨f,p,_⟩ := hC Y h1 h2 h3 B h4
    exact ⟨f,⟨p⟩⟩
  disk pos hc hr _ _ v hp := K.disk pos hc hr v hp

end OAI.NumberTheory.Transcendence.Exponential.RR.K
