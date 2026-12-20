module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Dress
public import OAI.NumberTheory.RankCircuits.XL.Iw.K

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Auto Filter
open scoped Topology
open Iw Module

/-! ## At p -/
variable (p : Primes) (n : ℕ)

abbrev Checks := Fin 3 → Fin (p.val ^ n)

def check (i : Checks p n) : Kq p := genpow p (fun k => i k)

lemma check_mem (i : Checks p n) : check p n i ∈ pool p 2 :=
  ball_le_pool p 2 (genpow_mem ..)

lemma check_cover (hp : 3 ≤ p.val) (k : Kq p) (hk : k ∈ pool p 2) :
    ∃ i, (check p n i)⁻¹ * k ∈ pool p (n+2) := by
  obtain ⟨a,ha,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hk
  obtain ⟨v,hv,u,hu⟩ := genpow_cover p hp n ha
  refine ⟨fun j => ⟨v j,hv j⟩, ?_⟩
  rw [← mul_assoc]
  apply Subgroup.mul_mem _ _ (center_le_pool _ _ hz)
  apply ((pool p (n+2)).mul_mem_cancel_right
    (center_le_pool _ _ (GL2.scalar_mem_center u))).mp
  exact ball_le_pool _ _ hu

lemma check_unique (hp : 3 ≤ p.val) (i j : Checks p n)
    (h : (check p n i)⁻¹ * check p n j ∈ pool p (n+2)) : i = j := by
  obtain ⟨a,ha,z,hz,e⟩ := Subgroup.mem_sup_of_normal_left.mp h
  obtain ⟨u,rfl⟩ := (GL2.mem_center _).mp hz
  have e' : (check p n i)⁻¹ * check p n j * GL2.scalar u⁻¹ ∈ ball p (n+2) := by
    rwa [← e, map_inv, mul_inv_cancel_right]
  funext k
  exact Fin.ext ((genpow_unique p hp e' k).eq_of_lt_of_lt (i k).isLt (j k).isLt)

/-! ## Product -/

variable (Q : Finset Primes)

abbrev Stones := Q → Fin (p.val ^ n)
abbrev Slots := Checks p n × Stones p n Q

def row : List Q := Finset.univ.toList
lemma row_nodup : (row Q).Nodup := Finset.nodup_toList _
lemma row_cover (q : Q) : q ∈ row Q := by simp [row]

variable {p n Q}

def stones (e : Stones p n Q) (l : List Q) : KA :=
  (l.map fun q : Q => KA.single q (diamond q) ^ (e q : ℕ)).prod

lemma stones_out (e : Stones p n Q) (l : List Q) (q : Primes)
    (h : ∀ k ∈ l, q ≠ k.val) :
    stones e l q = 1 := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    change (KA.single _ _ ^ _ * stones e l) q = _
    rw [Pi.mul_apply, Pi.pow_apply, KA.single_ne (h k List.mem_cons_self),
      one_pow, one_mul, ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))]

lemma stones_in (e : Stones p n Q) (l : List Q) (d : l.Nodup) (q : Q) (h : q ∈ l) :
    stones e l q = diamond q ^ (e q : ℕ) := by
  induction l with
  | nil => cases h
  | cons k l ih =>
    change (KA.single _ _ ^ _ * stones e l) q = _
    rw [Pi.mul_apply, Pi.pow_apply]
    obtain ⟨kn,d⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp h with rfl|h
    · rw [KA.single_self, stones_out, mul_one]
      exact fun s hs eq => kn ((Subtype.ext eq : q = s) ▸ hs)
    rw [KA.single_ne, one_pow, one_mul, ih d h]
    exact fun eq => kn ((Subtype.ext eq : q = k) ▸ h)

def grid (e : Slots p n Q) : KA :=
  KA.single p (check p n e.1) * stones e.2 (row Q)

lemma stones_absent (e : Stones p n Q) {q : Primes} (hq : q ∉ Q) :
    stones e (row Q) q = 1 :=
  stones_out _ _ _ (fun k _ eq => hq (eq ▸ k.property))

lemma grid_p (e : Slots p n Q) (np : p ∉ Q) :
    grid e p = check p n e.1 := by
  rw [grid, Pi.mul_apply, KA.single_self, stones_absent _ np, mul_one]

lemma grid_q (e : Slots p n Q) (np : p ∉ Q) {q} (hq : q ∈ Q) :
    grid e q = diamond q ^ (e.2 ⟨q,hq⟩ : ℕ) := by
  have qp : q ≠ p := fun h => np (h ▸ hq)
  rw [grid, Pi.mul_apply, KA.single_ne qp, one_mul]
  exact stones_in _ _ (row_nodup Q) ⟨q,hq⟩ (row_cover _ _)

lemma grid_out (e : Slots p n Q) {q} (qp : q ≠ p) (nq : q ∉ Q) :
    grid e q = 1 := by
  rw [grid, Pi.mul_apply, KA.single_ne qp, stones_absent _ nq, one_mul]

variable (p n Q)

/-- Larger level group for grid. -/
abbrev hiGrid (L : Level) := plug p 2 (rim Q L)

/-- Smaller level group for grid. -/
abbrev loGrid (L : Level) := plug p (n+2) (dress Q (p.val ^ n) L)

lemma grid_le (L) : loGrid p n Q L ≤ hiGrid p Q L :=
  (plug_mono _ _ dress_le).trans (plug_anti _ (by omega) _)

variable {p n Q}

lemma grid_mem (np : p ∉ Q) (L) (e : Slots p n Q) :
    grid e ∈ (hiGrid p Q L).ka := by
  rw [Level.mem_ka, hiGrid]
  intro q
  rcases eq_or_ne q p with rfl | qp
  · rw [plug_self, grid_p _ np]
    exact check_mem _ _ _
  rw [plug_ne _ _ qp]
  by_cases hq : q ∈ Q
  · rw [rim_in hq, grid_q _ np hq]
    exact Subgroup.pow_mem _ (diamond_mem _) _
  rw [grid_out _ qp hq]
  exact Subgroup.one_mem _

structure GridOK (p : Primes) (n : ℕ) (Q : Finset Primes) : Prop where
  hp : 3 ≤ p.val
  np : p ∉ Q
  ord (q) : orderOf (gem q) = q.val - 1
  dv (q) : q ∈ Q → p.val ^ n ∣ q.val - 1

namespace GridOK
variable (ok : GridOK p n Q)
include ok

lemma ne {q} (hq : q ∈ Q) : q ≠ p := fun e => ok.np (e ▸ hq)

lemma cover (L) (g : KA) (hg : g ∈ (hiGrid p Q L).ka) :
    ∃ e : Slots p n Q, (grid e)⁻¹ * g ∈ (loGrid p n Q L).ka := by
  rw [Level.mem_ka, hiGrid] at hg
  obtain ⟨i, hi⟩ := check_cover p n ok.hp (g p) (by simpa using hg p)
  have aux (q : Q) : ∃ j : Fin (p.val ^ n),
      (diamond q ^ (j : ℕ))⁻¹ * g q ∈ cut q (p.val ^ n) :=
    (cut_reps _ _ (ok.dv _ q.2) (ok.ord _) _
      (by rw [← rim_in (L := L) q.2, ← plug_ne (L := rim Q L) 2 (ok.ne q.2)]; exact hg _)).exists
  choose j hj using aux
  refine ⟨(i,j), ?_⟩
  rw [Level.mem_ka, loGrid]
  intro q
  rw [Pi.mul_apply, Pi.inv_apply]
  rcases eq_or_ne q p with rfl|qp
  · rw [plug_self, grid_p _ ok.np]
    exact hi
  rw [plug_ne _ _ qp]
  by_cases hq : q ∈ Q
  · rw [dress_in hq, grid_q _ ok.np hq]
    exact hj ⟨q,hq⟩
  rw [dress_out hq, grid_out _ qp hq, inv_one, one_mul]
  simpa [qp,hq] using hg q

lemma unique (L) (e f : Slots p n Q)
    (h : (grid e)⁻¹ * grid f ∈ (loGrid p n Q L).ka) : e = f := by
  rw [Level.mem_ka, loGrid] at h
  simp only [Pi.mul_apply, Pi.inv_apply] at h
  apply Prod.ext
  · exact check_unique p n ok.hp _ _ (by simpa [grid_p _ ok.np] using h p)
  funext q
  rcases q with ⟨q,hq⟩
  have hk := h q
  rw [plug_ne _ _ (ok.ne hq), dress_in hq, grid_q _ ok.np hq, grid_q _ ok.np hq] at hk
  refine (cut_reps _ _ (ok.dv q hq) (ok.ord q) _
    ((flag q 1).pow_mem (diamond_mem q) (f.2 ⟨q,hq⟩ : ℕ))).unique hk ?_
  rw [inv_mul_cancel]
  exact Subgroup.one_mem _
