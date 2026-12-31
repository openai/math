module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart.Board
public import OAI.NumberTheory.Langlands.SeedTransport
public import OAI.NumberTheory.Langlands.AbelEnd
import OAI.NumberTheory.Langlands.NFlag.Erase

/-!
# Symbol engine for flags

Main theorem `mount`: use
a scaled functor (adding slot payloads) with natural Δ-action. Given
a column dictionary on Δ, we can meet the cost bounds in `Show` for
any book of dispatch requests. P: pointers, Y: active slot label, R:
reservoir. Δ-action need not be clear. Output flag close to a repeated
flag coming through the functor.

* Dispatch simulation: one rational matrix for an entire gate.
* Penalty and truncation of high columns.
* Seed activation via matrix-unit erasure.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart

open NFlag bipro
open scoped Classical

variable {P Y R Δ : Type} [Ring Δ]

abbrev Fore (d : ℕ) (P Y : Type) := Letter d × P × Y

/-- A matrix request multiplexed along the P-index. Reads one sector
for each output sector. -/
structure Dispatch (P Y R Δ : Type) where
  w : ℕ
  read : P → P
  gate : P → Matrix (Y × R) (Y × R) Δ

variable [Algebra ℚ Δ] {d : ℕ} (board : Board Δ d)

structure Valid (g : Dispatch P Y R Δ) : Prop where
  le : 2*g.w ≤ d
  tint : ∀ p i j, g.gate p i j ∈ board.tint g.w

def ink (w : ℕ) (a : Δ) (s : Letter d) : Letter d → ℚ :=
  if h : a ∈ board.tint w then (h s).choose else 0

theorem ink_spec {w b : ℕ} {a} (h : a ∈ board.tint w) (s : Letter d) (l : b+w ≤ d) :
    ∑ t, ink board w a s t • board.col (b+w) t = a * board.col b s := by
  simpa only [ink,dite_eq_left h] using (h s).choose_spec b l

def req (g : Dispatch P Y R Δ) :
    Matrix (Fore d P Y × R) (Fore d P Y × R) ℚ := Matrix.of
  fun ((t,p,y),r) ((s,q,z),u) =>
    if g.read p = q then ink board g.w (g.gate p (y,r) (z,u)) s t else 0

variable [Finite P] [Finite Y] [Finite R] {C : Ac} {W : C}
  (φ : Δ →+* Mor W W)

def load (b : ℕ) (p : P) :
    Mor (copies (Fore d P Y × R) W) (copies (Y × R) W) :=
  lift fun (y,r) => ∑ t, proj _ ((t,p,y),r) ≫ₐ φ (board.col b t)

omit [Algebra ℚ Δ] in
theorem load_entry (b : ℕ) (p : P) (i : Y × R) (s : Letter d) (q : P) (z : Y) (u : R) :
    entry (load board φ b p) i ((s,q,z),u) =
    if i = (z,u) ∧ p = q then φ (board.col b s) else 0 := by
  obtain ⟨y,r⟩ := i
  rw [entry,load,lift_proj,Mor.seq_sum]
  simp only [← Mor.seq_assoc]
  rw [Finset.sum_eq_single s]
  · split
    · rename_i h
      obtain ⟨h,rfl⟩ := h; cases h; simp
    · rw [incl_proj_ne, Mor.zero_seq]
      rintro h; cases h; rename_i k; exact k ⟨rfl,rfl⟩
  · intro t _ h
    rw [incl_proj_ne _ (by simp [Ne.symm h]),Mor.zero_seq]
  · simp

omit [Algebra ℚ Δ] in
theorem load_comm {a} (h : ∀ b s, Commute a (board.col b s)) (b : ℕ) (p : P) :
    load (Y:=Y) (R:=R) board φ b p ≫ₐ bipro.map (fun _ => φ a) =
    bipro.map (fun _ => φ a) ≫ₐ load board φ b p := by
  apply bipro.ext; rintro i ⟨⟨s,q,z⟩,u⟩
  rw [entry_seq_map,entry_map_seq,load_entry]
  split
  · exact ((h _ _).map φ).eq
  · simp

omit [Algebra ℚ Δ] in
theorem into_load (b : ℕ) (p : P)
    (f : Mor (copies (Fore d P Y × R) W) (copies (Fore d P Y × R) W))
    (y : Y) (r : R) (j) :
    entry (f ≫ₐ load board φ b p) (y,r) j =
    ∑ t, entry f ((t,p,y),r) j ≫ₐ φ (board.col b t) := by
  rw [entry,Mor.seq_assoc,load,lift_proj,Mor.seq_sum,Mor.seq_sum]
  simp only [entry,Mor.seq_assoc]

def op {I : Type} [Finite I] (g : Matrix I I Δ) :
    Mor (copies I W) (copies I W) := matrix fun i j => φ (g i j)

theorem req_spec [QLinear C] {g : Dispatch P Y R Δ}
    (h : Valid board g) {b} (l : b + g.w ≤ d) (p) :
    load board φ b (g.read p) ≫ₐ op φ (g.gate p) =
    scalar W (req board g) ≫ₐ load board φ (b+g.w) p := by
  let := Fintype.ofFinite (Y × R)
  apply bipro.ext; rintro ⟨y,r⟩ ⟨⟨s,q,z⟩,u⟩
  rw [into_load,entry_seq, Finset.sum_eq_single (z,u)]
  · rw [load_entry,op,entry_matrix]
    by_cases e : g.read p = q
    · simp only [entry_scalar,req,Matrix.of_apply,e,ite_true,and_self,Mor.qsmul_seq,Mor.aid_seq]
      rw [← Mor.mul_def,← map_mul, ← ink_spec board (h.tint _ _ _) s l,map_sum]
      simp only [map_rat_smul]
    · simp [entry_scalar,req,e]
  · intro i _ hi; simp [load_entry,hi]
  · simp

variable [Abel C]

omit [Algebra ℚ Δ] in
theorem load_tuple (b) (p : P) (x : Fore d P Y × R → El W) :
    load board φ b p (tuple x) =
    tuple (fun (y,r) => ∑ s, φ (board.col b s) (x ((s,p,y),r))) := by
  apply el_ext
  rintro ⟨y,r⟩
  rw [← Mor.seq_apply,load,lift_proj,proj_tuple,Mor.sum_apply]
  simp

omit [Algebra ℚ Δ] in
theorem load_upper {V : Sb (copies R W)}
    (h : ∀ a, (bipro.map (fun _ => φ a)).Sends V V) (b) (p : P) :
    (load board φ b p).push (V.replicate (Fore d P Y)) ≤ V.replicate Y := by
  rw [← Mor.sends_iff_push]
  intro x
  rw [← tuple_eta x,Sb.mem_replicate,load_tuple,Sb.mem_replicate]
  intro hx y
  convert V.sum_mem (s := Finset.univ) (fun s _ => h (board.col b s) (hx (s,p,y))) using 1
  apply el_ext; intro r; simp [Mor.map_sum]

omit [Algebra ℚ Δ] in
theorem load_lower (V : Sb (copies R W)) (p : P) :
    V.replicate Y ≤ (load board φ 0 p).push (V.replicate (Fore d P Y)) := by
  obtain ⟨s,e⟩ := board.alive
  intro x
  rw [← tuple_eta x,Sb.mem_replicate]
  intro hx
  refine ⟨tuple (fun ((t,_,y),r) => if t = s then proj (fun _ => W) (y,r) x else 0), ?_,?_⟩
  · rw [Sb.mem_replicate]
    rintro ⟨t,q,y⟩
    by_cases h : t = s
    · simpa [h] using hx y
    · simp [h]
  · rw [load_tuple]
    congr 1
    funext ⟨y,r⟩
    dsimp only
    rw [Finset.sum_eq_single s]
    · simp [e,Mor.one_def]
    · intro t _ ht; simp [ht]
    · simp

variable {n : ℕ}

structure Batch (φ : Δ →+* Mor W W) (d : ℕ) (P Y R : Type) [Finite P] [Finite Y] [Finite R]
    (n : ℕ) where
  pen : ℕ
  gap : ℕ
  slack : 4*gap ≤ pen*d
  F : NFlag n (Sb (copies (Fore d P Y × R) W))
  Z : NFlag n (Sb (copies R W))
  fInv (a) : Loss (bipro.map (fun _ => φ a)) F F 0
  zInv (a) : Loss (bipro.map (fun _ => φ a)) Z Z 0
  upper (i) : F.ge (i+gap) ≤ (Z.replicate (Fore d P Y)).ge i
  lower (i) : (Z.replicate (Fore d P Y)).ge (i+gap) ≤ F.ge i

namespace Batch

variable {φ} (u : Batch φ d P Y R n)

section
omit [Algebra ℚ Δ]

def part (p : P) (i b : ℕ) :=
  (load board φ b p).push (u.F.ge (i + u.pen*b))

def level (p) (i) :=
  (Finset.range (d/2+1)).sup (u.part board p i)

theorem first (p) (i) :
    (load board φ 0 p).push (u.F.ge i) ≤ u.level board p i := by
  simpa only [level,part,mul_zero,add_zero] using Finset.le_sup
    (f := u.part board p i) (s := Finset.range (d/2+1)) (b := 0) (by simp)

def flag (p : P) : NFlag n (Sb (copies (Y × R) W)) where
  ge := u.level board p
  anti _ _ h := Finset.sup_mono_fun fun _ _ =>
    Mor.push_mono _ (u.F.anti (Nat.add_le_add_right h _))
  at_zero := by
    apply top_unique
    rw [← (u.Z.replicate Y).at_zero,ge_replicate]
    refine (load_lower board φ _ p).trans (le_trans ?_ (u.first board p 0))
    exact Mor.push_mono _ (by rw [u.F.at_zero]; exact le_top)
  at_end := by
    apply bot_unique
    refine Finset.sup_le fun b _ => ?_
    rw [part,u.F.ge_eq_bot (by omega),Mor.push_bot]

theorem cap {i j b} (h : j+u.gap ≤ i+u.pen*b) (p) :
    u.part board p i b ≤ (u.Z.replicate Y).ge j :=
  (Mor.push_mono _ ((u.F.anti h).trans (u.upper j))).trans
    (load_upper _ _ (fun a => u.zInv a j) b p)

theorem fw_le (i p) :
    (u.flag board p).ge (i+u.gap) ≤ (u.Z.replicate Y).ge i :=
  Finset.sup_le fun _ _ => u.cap board (Nat.le_add_right ..) p

theorem bw_le (i p) :
    (u.Z.replicate Y).ge (i+u.gap) ≤ (u.flag board p).ge i :=
  (load_lower board φ _ p).trans ((Mor.push_mono _ (u.lower i)).trans (u.first board p i))

theorem include_all (p) (i b) :
    u.part board p i b ≤ (u.flag board p).ge i := by
  by_cases h : b ≤ d/2
  · exact Finset.le_sup (f := u.part board p i) (by simp [h])
  · refine (u.cap board ?_ p).trans (u.bw_le board i p)
    have k := u.slack.trans (Nat.mul_le_mul_left _ (by omega : d ≤ b*2))
    rw [← mul_assoc] at k
    omega

theorem slide (p q) (f : Mor (copies (Y × R) W) (copies (Y × R) W))
    {c w : ℕ} {a} (h : Loss a u.F u.F c)
    (sl : ∀ b, 2*b ≤ d →
      load board φ b p ≫ₐ f = a ≫ₐ load board φ (b+w) q) :
    Loss f (u.flag board p) (u.flag board q) (c + u.pen*w) := by
  intro i
  rw [Mor.sends_iff_pull]
  refine Finset.sup_le (f := u.part board p _) fun b l => ?_
  rw [Finset.mem_range] at l
  rw [← Mor.push_le_iff,part,← Mor.seq_push,sl b (by omega),Mor.seq_push]
  refine le_trans (Mor.push_mono _ ?_) (u.include_all board q i (b+w))
  rw [show i + (c + u.pen*w) + u.pen*b = i + u.pen*(b+w) + c by rw [mul_add]; omega]
  exact Mor.sends_iff_push.mp (h _)

theorem stable {a} (ha : ∀ b s, Commute a (board.col b s)) (p) :
    Loss (bipro.map (fun _ => φ a)) (u.flag board p) (u.flag board p) 0 := by
  simpa using u.slide board p p _ (w := 0) (u.fInv a) (fun b _ => load_comm _ _ ha b p)

end

/-- Request bound through the dictionary; uniform even when each
pointer reads a different sector and uses a different matrix. -/
theorem loss [QLinear C] {g : Dispatch P Y R Δ}
    (l : Valid board g) {c} (h : u.F.MatLoss (req board g) c) (p) :
    Loss (op φ (g.gate p)) (u.flag board (g.read p)) (u.flag board p) (c + u.pen*g.w) :=
  u.slide board _ _ _ h (fun _ e => req_spec _ _ l (by have := l.le; omega) p)

end Batch

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart

open InformationTheory.Langlands

open NFlag bipro

variable {C D : Ac.{0}} {Δ : Type} [Ring Δ]

/-- Adding slots to every object. Δ acts naturally after adding the slots. -/
structure Harness (C D : Ac.{0}) [Abel C] [Abel D] [Measured C] [Measured D]
    (Δ : Type) [Ring Δ] where
  f : AF C D
  φ (X) : Δ →+* Mor (f X) (f X)
  natural (a) {X Y} (g : Mor X Y) : f.map g ≫ₐ φ Y a = φ X a ≫ₐ f.map g
  scales : ∃ r > 0, f.Scales r

variable [Abel C] [Abel D] [Measured C] [Measured D] (H : Harness C D Δ)
  {n : ℕ} {I : Type} [Finite I] {X : C}

theorem Harness.inv (F : NFlag n (Sb (copies I X))) (a) :
    Loss (bipro.map (fun _ => H.φ X a)) (F.array H.f) (F.array H.f) 0 := by
  let u : AT H.f H.f := ⟨fun X => H.φ X a, H.natural a⟩
  have h : Loss (H.φ _ a) (F.transport H.f) (F.transport H.f) 0 :=
    fun i => u.sends_sub _
  refine h.along _ _ (ext_in (fun i => ?_))
  rw [Mor.seq_assoc, AF.biproIso_hom_proj, Mor.seq_assoc,
    map_proj, AF.biproIso_hom_proj_seq,H.natural]

theorem Harness.pos (h : 0 < len C X) : 0 < len D (H.f X) := by
  obtain ⟨_,p,r⟩ := H.scales
  rw [r.len_mul]
  exact mul_pos p h

def factor (A : ℕ) := 1000*A
def slack (A d : ℕ) := 10*A*d
def charge (A k w : ℕ) := A*(k+2) + 100*A*w

variable {P Y R : Type} [Finite P] [Finite Y] [Finite R] [Algebra ℚ Δ]
  {A d L : ℕ}

structure Show (A d L : ℕ) (board : Board Δ d)
    (book : KraftBook (Dispatch P Y R Δ))
    (X : C) {n : ℕ}
    (F : P → NFlag n (Sb (copies (Y × R) (H.f X))))
    (Z : NFlag n (Sb (copies R (H.f X)))) : Prop where
  pos : 0 < len D (H.f X)
  lower : (L : ℝ) ≤ factor A * Z.switchRms ^ 2
  clear : ∃ Z₀ : NFlag n (Sb (copies R X)), Z = Z₀.array H.f
  fw (p) : Loss (aid _) (F p) (Z.replicate Y) (slack A d)
  bw (p) : Loss (aid _) (Z.replicate Y) (F p) (slack A d)
  inv (a) (h : ∀ b s, Commute a (board.col b s)) (p) :
    Loss (bipro.map (fun _ => H.φ X a)) (F p) (F p) 0
  zinv (a) : Loss (bipro.map (fun _ => H.φ X a)) Z Z 0
  paid : book.All (fun g k => Valid board g → ∀ p,
    Loss (op (H.φ X) (g.gate p)) (F (g.read p)) (F p) (charge A k g.w))

def threshold (A d : ℕ) := A + A * (4 * slack A d)^2 + 1

private theorem large {x y : ℝ} (hx : 0 ≤ x) (h : (L : ℝ) ≤ A * x^2)
    (t : threshold A d ≤ L) (g : x ≤ y + 2 * slack A d) :
    (L : ℝ) ≤ factor A * y^2 := by
  have q : (A:ℝ) * (4 * slack A d)^2 < L := by
    exact_mod_cast (show A * (4 * slack A d)^2 < L by unfold threshold at t; omega)
  have v : (4 : ℝ) * slack A d < x := by
    by_contra! s
    exact (q.trans_le h).not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx s _) (by positivity))
  calc
    _ ≤ _ := h
    _ ≤ A * (2*y)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith) _) (by positivity)
    _ = 4 * A * y^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold factor; push_cast; gcongr; norm_num) (sq_nonneg _)

variable [QLinear C] [QLinear D]
  (board : Board Δ d) (book : KraftBook (Dispatch P Y R Δ))

private theorem assemble [Nonempty (Fore d P Y)] [Nonempty R] (t : threshold A d ≤ L)
    (pos : 0 < len C X) (F : NFlag n (Sb (copies (Fore d P Y × R) X)))
    (sw : (L : ℝ) ≤ A * F.switchRms ^ 2)
    (unit : ∀ a b, F.MatLoss (units R a b) (slack A d))
    (paid : book.All (fun g k => F.MatLoss (req board g) (A*(k+2)))) :
    ∃ (X : C) (n : ℕ), ∃ F Z, Show H A d L board book X (n:=n) F Z := by
  let K := Fore d P Y
  let k : K := Classical.ofNonempty
  let o := WellOrderingRel.isWellOrder.linearOrder (α := K)
  let Z := (F.group (Equiv.refl _)).head o k
  have s : (L : ℝ) ≤ factor A * (Z.array H.f).switchRms^2 := by
    obtain ⟨_,hp,hr⟩ := H.scales
    rw [switchRms_array _ hr hp]
    exact large F.switchRms_nonneg sw t (F.head_switch o k unit)
  have h := F.close_units o k unit
  let u : Batch (H.φ X) d P Y R n := {
    pen := 100*A
    gap := slack A d
    slack := by unfold slack; rw [← mul_assoc,← mul_assoc]; gcongr; decide
    F := F.array H.f
    Z := Z.array H.f
    fInv := H.inv F
    zInv := H.inv Z
    upper := fun i => by
      rw [← array_replicate]
      exact Mor.push_mono _ (H.f.sub_mono (h.1 i))
    lower := fun i => by
      rw [← array_replicate]
      exact Mor.push_mono _ (H.f.sub_mono (h.2 i))
  }
  exact ⟨X,n,u.flag board,u.Z,{
    pos := H.pos pos
    lower := s
    clear := ⟨Z,rfl⟩
    fw := fun p i => Mor.sends_aid_iff.mpr (u.fw_le board i p)
    bw := fun p i => Mor.sends_aid_iff.mpr (u.bw_le board i p)
    inv := fun _ g => u.stable board g
    zinv := u.zInv
    paid := fun i v p => u.loss board v ((paid i).array H.f) p
  }⟩

theorem mount (seed : SeedAt C A)
    {p y : ℕ} (pCard : Nat.card P = 2^p) (yCard : Nat.card Y = 2^y)
    (rCard : Nat.card R = 2^L) (hp : p ≤ d) (hy : y ≤ d)
    (hd : 0 < d) (t : threshold A d ≤ L) :
    ∃ (X : C) (n : ℕ), ∃ F Z, Show H A d L board book X (n:=n) F Z := by
  let := Fintype.ofFinite P
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite R
  rw [Nat.card_eq_fintype_card] at pCard yCard rCard
  let K := Fore d P Y
  let k := 2*d+(p+y)
  have ck : Fintype.card K = 2^k := by simp [K,k,Fore,Letter,pCard,yCard,pow_add]
  have ck2 : Fintype.card (K × K) ≤ 2^(k+k) := by rw [Fintype.card_prod,ck,← pow_add]
  have : Nonempty (Fore d P Y) := Fintype.card_pos_iff.mp (by change 0 < Fintype.card K; rw [ck]; positivity)
  have : Nonempty R := Fintype.card_pos_iff.mp (by rw [rCard]; positivity)
  obtain ⟨X,pos,n,F,h,sw⟩ := seed (k+L) (by unfold threshold at t; omega)
    (K × R) (by rw [Fintype.card_prod,ck,rCard,← pow_add])
    ((KraftBook.table _ ck2 (fun p => .one (units R p.1 p.2))).pair (book.map (req board)))
  refine assemble H board book t pos F (le_trans (by simp) sw) ?_ ?_
  · intro a b
    refine Loss.mono (h.left.table (a,b)).one ?_
    rw [slack,mul_comm 10,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  · exact fun i => Loss.mono (h.right.map i) (Nat.mul_le_mul_left _ (by omega))

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart
