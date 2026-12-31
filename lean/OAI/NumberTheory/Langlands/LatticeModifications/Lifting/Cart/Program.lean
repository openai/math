module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart.Seed
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.GridAPI

/-!
# Gate program for pointer grids

`available` combines d-independent dispatch fees with the grid
schedules. B is uniform in p and alphabet; w is essentially the
price per payload/operator, with the alphabet of size ≤ 2^w.
There are Y slots, where |Y| is doubly exponential in p. Hence
payloads at the active slot have low price while splitting by Y
has higher price.

The low price works because the request is one block-diagonal
instruction (reading each slot), sent only once. Pointer indices
can also control arbitrary catalog gates; moves between pointer
flags likewise cost one instruction per direction. Each instruction
uniformly shifts dictionary levels by a prescribed weight (zero
for moves and split projectors, one for catalog, w for payloads).

The parameters are in the critical order: after the grid specifies
a finite entry set, we choose the dictionary covering those entries
and payloads, **then** comparison gap and reservoir, and finally
send all seed requests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart

open InformationTheory.Langlands

open scoped Ac

open bipro NFlag Walk
open scoped Classical

variable {Λ Δ Y J : Type} [CommRing Λ] [Ring Δ]

/-- Abstract slot alphabet: a commuting coefficient algebra Λ acting
on a Δ-wire, and extra payload operators (indexed by J). -/
structure Sets (Λ Δ Y J : Type) [CommRing Λ] [Ring Δ] where
  base : Λ →+* Δ
  hit : Y → J → Δ
  comm (a y j) : Commute (base a) (hit y j)
  other {y z} (h : y ≠ z) (i j) : Commute (hit y i) (hit z j)

variable {R : Type}

/-- Splitter by one active index. -/
def shutter {D : Ac} (W : D) [Finite R] [Finite Y] (y : Y) :
    Mor (copies (Y × R) W) (copies (Y × R) W) :=
  bipro.map fun i => if i.1 = y then aid _ else 0

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
  (s : Sets Λ Δ Y J) (H : Harness C D Δ)

def act (X : C) := (H.φ X).comp s.base

def step (X : C) [Finite R] [Finite Y] (j : J) :
    Mor (copies (Y × R) (H.f X)) (copies (Y × R) (H.f X)) :=
  bipro.map fun i => H.φ X (s.hit i.1 j)

abbrev Catalog (Λ Y R : Type) := KraftBook (ℕ → Matrix (Y × R) (Y × R) Λ)

/-- Output on the large pointer/reservoir. The shared reference flag is
clear: factors through H.f. -/
structure Roll [Finite R] [Finite Y] (B gap m p u w : ℕ) (b : Catalog Λ Y R)
    (X : C) {n : ℕ}
    (F : ℕ → NFlag n (Sb (copies (Y × R) (H.f X))))
    (Z : NFlag n (Sb (copies R (H.f X)))) : Prop where
  pos : 0 < len D (H.f X)
  clear : ∃ Z₀ : NFlag n (Sb (copies R X)), Z = Z₀.array H.f
  edge (i) (h : i < 2*2^p) :
    Loss (aid _) (F i) (F (i/2)) B ∧ Loss (aid _) (F (i/2)) (F i) B
  leaf (i) (h : i < 2*2^p) : Grid.Leaf (act s H X) B gap m u i b (F i) Z
  step (j) : Loss (step s H X j) (F 1) (F 1) (B*w)
  shutter (y) : Loss (shutter _ y) (F 1) (F 1) (B * (spanN m p + 1))

namespace Program

structure Display [Algebra ℚ Λ] [Algebra ℚ Δ] (w : ℕ) (T : Set Λ)
    {d} (r : Board Δ d) : Prop where
  read (a) (ha : a ∈ Submodule.span ℚ T) : s.base a ∈ r.tint 1
  pay (y j) : s.hit y j ∈ r.tint w
  comm (a b l) : Commute (s.base a) (r.col b l)

theorem display [Algebra ℚ Λ] [Algebra ℚ Δ] [Finite Y] [Fintype J]
    {w : ℕ} (hw : 0 < w) (card : Fintype.card J ≤ 2^w)
    {T : Set Λ} (fin : T.Finite) (k : ℕ) :
    ∃ d ≥ k, ∃ r : Board Δ d, Display s w T r := by
  let := fin.fintype
  let := Fintype.ofFinite Y
  have com (a b : Λ) : Commute (s.base a) (s.base b) :=
    (Commute.all a b).map s.base
  let tray : Tray Δ (Y ⊕ T) := {
    alpha := Sum.elim (fun _ => J) (fun _ => Unit)
    fin := by rintro (_|_) <;> dsimp <;> infer_instance
    w := Sum.elim (fun _ => w) (fun _ => 1)
    pos := by rintro (_|_) <;> simp [hw]
    card := by
      rintro (_|_)
      · exact card
      · change Fintype.card Unit ≤ 2^1; simp
    a := Sum.rec (fun y => s.hit y) (fun a _ => s.base a.val)
    comm := by
      rintro (_|_) (_|_) h i j
      · exact s.other (fun e => h (congrArg _ e)) i j
      · exact (s.comm ..).symm
      · exact s.comm ..
      · exact com ..
  }
  obtain ⟨d,ld,r,h,g⟩ := tray.board k
  refine ⟨d,ld,r,?_,fun y j => h (.inl y) j,
    fun a => g _ (fun i b => ?_)⟩
  · intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact h (.inr ⟨x,hx⟩) ()
    | zero => simp
    | add _ _ _ _ f g => rw [_root_.map_add]; exact add_mem f g
    | smul _ _ _ f => rw [map_rat_smul]; exact Submodule.smul_mem _ _ f
  · cases i with
    | inl _ => exact s.comm ..
    | inr _ => exact com ..

abbrev Ptr (p : ℕ) := Fin (2*2^p)

variable {p : ℕ}

def idx (i : ℕ) : Ptr p := ⟨i % _, Nat.mod_lt _ (by positivity)⟩

def rd (dir : Fin 3) (i : Ptr p) : Ptr p :=
  if dir.val = 2 then idx (i.val/2) else idx (2*i.val+dir.val)

def diag (k : ℕ) (f : Ptr p → Ptr p) (a : Y → Δ) :
    Dispatch (Ptr p) Y R Δ :=
  ⟨k,f,fun _ => Matrix.of fun i j => if i=j then a i.1 else 0⟩

def script (p : ℕ) (g : ℕ → Matrix (Y × R) (Y × R) Λ) :
    Dispatch (Ptr p) Y R Δ :=
  ⟨1,id,fun i => Matrix.of fun j k => s.base (g i.val j k)⟩

variable [Fintype Y] [Fintype J] {A d m w u n : ℕ}

def orders (h : Fintype.card J ≤ 2^w) (hy : Fintype.card Y = 2^(spanN m p))
    (b : Catalog Λ Y R) : KraftBook (Dispatch (Ptr p) Y R Δ) :=
  let edge := KraftBook.table 2 (ι := Fin 3) (by simp)
    (fun i => KraftBook.one (diag 0 (rd i) (fun _ : Y => (1 : Δ))))
  let pay := KraftBook.table w h
    (fun j => KraftBook.one (diag w id (fun y => s.hit y j)))
  let shut := KraftBook.table _ hy.le
    (fun y => KraftBook.one (diag 0 id (fun z => if z=y then (1 : Δ) else 0)))
  (edge.pair (b.map (script s p))).pair (pay.pair shut)

theorem cost (A k w v : ℕ) (hv : 1 ≤ v) (hk : k ≤ 4*v) (hw : w ≤ v) :
    charge A k w ≤ factor A * v := by
  rw [charge, factor, mul_comm 100 A, mul_comm 1000 A, mul_assoc,mul_assoc, ← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem roll [Algebra ℚ Λ] [Algebra ℚ Δ] [Finite R]
    {b : Catalog Λ Y R} {T : Set Λ}
    {h : Fintype.card J ≤ 2^w} {hy : Fintype.card Y = 2^(spanN m p)}
    {X : C} {F : Ptr p → NFlag n (Sb (copies (Y × R) (H.f X)))} {Z}
    {r : Board Δ d} (display : Display s w T r)
    (hw : 0 < w) (hd : 2*w ≤ d)
    (hb : b.All (fun g _ => ∀ i j k, g i j k ∈ Submodule.span ℚ T))
    (sh : Show H A d (Grid.bits m u) r (orders s h hy b) X F Z) :
    Roll s H (factor A) (slack A d) m p u w b X (fun i => F (idx i)) Z := by
  let pays (g : Dispatch (Ptr p) Y R Δ) (z : ℕ) :=
    Valid r g → ∀ p, Loss (op (H.φ X) (g.gate p)) (F (g.read p)) (F p) (charge A z g.w)
  have read {z k : ℕ} {f : Ptr p → Ptr p} {a : Y → Δ}
      (l : pays (diag k f a) z) (le : k ≤ w) (t : ∀ y, a y ∈ r.tint k) (i) :
      Loss (bipro.map (fun j => H.φ X (a j.1))) (F (f i)) (F i) (charge A z k) := by
    have v : Valid r (diag (R:=R) k f a) := by
      refine ⟨show 2*k ≤ d by omega,fun p j m => ?_⟩
      by_cases e : j = m <;> simp [diag,e,t]
    convert l v i using 1 <;> try rfl
    refine bipro.ext fun j m => ?_
    by_cases e : j = m
    · simp [op,diag,e]
    · simp [op,diag,e,entry_map_ne _ e]
  have z := sh.paid
  unfold orders at z
  refine ⟨sh.pos,sh.clear,?_,?_,?_,?_⟩
  · intro i hi
    have edge (d' : Fin 3) (v : Ptr p) :
        Loss (aid _) (F (rd d' v)) (F v) (factor A) := by
      have t := read (z.left.left.table d').one (by omega) (fun _ => r.one) v
      simp only [map_one,Mor.one_def,map_aid] at t
      refine t.mono ?_
      simpa using cost A 4 0 1 (by decide) (by decide) (by decide)
    have eq₁ : rd (p:=p) 2 (idx i) = idx (i/2) := by
      simp [rd,idx,Nat.mod_eq_of_lt hi]
    let c : Fin 3 := ⟨i%2, by omega⟩
    have eq₂ : rd (p:=p) c (idx (i/2)) = idx i := by
      simp [rd,idx,c,show 2*(i/2)+i%2=i by omega, show i%2 ≠ 2 by omega,
        Nat.mod_eq_of_lt (by omega : i/2 < 2*2^p)]
    exact ⟨eq₂ ▸ edge c _, eq₁ ▸ edge 2 _⟩
  · intro i hi
    refine ⟨fun a => sh.inv _ (display.comm a) _, fun a => sh.zinv _, sh.lower, sh.fw _, sh.bw _, ?_⟩
    intro j
    have v : Valid r (script s p (b.gate j)) :=
      ⟨show 2*1 ≤ d by omega, fun i l q => display.read _ (hb j _ _ _)⟩
    have t := z.left.right.map j v (idx i)
    change Loss (Grid.op (act s H X) (b.gate j ((idx (p:=p) i).val))) (F _) (F _)
      (charge A _ 1) at t
    rw [show (idx (p:=p) i).val = i from Nat.mod_eq_of_lt hi] at t
    exact t.mono (cost _ _ _ _ (by omega) (by omega) (by omega))
  · intro j
    exact (read (z.right.left.table j).one le_rfl (fun y => display.pay y j) (idx 1)).mono
      (cost _ _ _ _ hw (by omega) le_rfl)
  · intro y
    have t := read (z.right.right.table y).one (by omega)
      (fun z => by split; exact r.one; exact zero_mem _) (idx 1)
    simp only [apply_ite (H.φ X),map_one,_root_.map_zero,Mor.one_def,id_eq] at t
    exact t.mono (cost _ _ _ _ (by omega) (by omega) (by omega))

end Program

open Program Filter

/-- Reservoir scope: m B are fixed first; then arbitrary slot action,
then a choice of reservoir and book. -/
def Available (C D : Ac.{0}) [Abel C] [Measured C] [Abel D] [Measured D]
    (B m : ℕ) : Prop :=
  ∀ {p w : ℕ} {Λ Δ Y J : Type} [CommRing Λ] [Ring Δ]
    [Algebra ℚ Λ] [Algebra ℚ Δ] [Finite Y] [Finite J],
    Nat.card Y = 2 ^ spanN m p → 0 < w → Nat.card J ≤ 2^w →
    ∀ (s : Sets Λ Δ Y J) (H : Harness C D Δ)
      (t : Y → Λˣ), (∀ y z, y ≠ z → IsUnit ((t y : Λ) - (t z : Λ))) →
    ∃ (R : Type) (_ : Finite R) (_ : Nonempty R) (gap u : ℕ)
      (b : Catalog Λ Y R) (X : C) (n : ℕ), ∃ F Z,
      Grid.Works B gap m p u t b ∧ Roll s H B gap m p u w b X (n:=n) F Z

theorem available [QLinear C] [QLinear D] (seed : HasSeed C) (grid : PointerGrid) :
    ∃ B m, Available C D B m := by
  obtain ⟨A,hA,start⟩ : ∃ A, 0 < A ∧ SeedAt C A := by
    obtain ⟨a,h⟩ := seed
    exact ⟨a+1, by omega,h.mono (by omega)⟩
  obtain ⟨m,mh,g⟩ := grid (factor A) (by unfold factor; positivity)
  refine ⟨factor A,m,?_⟩
  intro p w Λ Δ Y J _ _ _ _ _ _ hy hw h s H t ht
  obtain ⟨T,ft,tail⟩ := g p Y hy Λ t ht
  let := Fintype.ofFinite J
  let := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨d,hd,r,disp⟩ := display s hw h ft (spanN m p + p + 2*w + 1)
  obtain ⟨u,hb,hu⟩ := ((tail (slack A d)).and (eventually_ge_atTop (threshold A d))).exists
  have large : threshold A d ≤ Grid.bits m u :=
    hu.trans (le_trans (by have := Nat.lt_two_pow_self (n:=u); omega)
      (Nat.le_mul_of_pos_left _ (by omega : 0 < m)))
  let R := Fin (2 ^ Grid.bits m u)
  have rc : Nat.card R = 2 ^ Grid.bits m u := Nat.card_fin _
  obtain ⟨b,hb,works⟩ := hb R rc
  have cp : Nat.card (Ptr p) = 2 ^ (p+1) := by rw [pow_succ,mul_comm]; exact Nat.card_fin _
  obtain ⟨X,n,F,Z,sh⟩ := mount H r (orders s h (by simpa using hy) b)
    start cp hy rc (by omega) (by omega) (by omega) large
  exact ⟨R,inferInstance,inferInstance,_,_,_,_,_,_,_,works,
    roll s H disp hw (by omega) hb sh⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart
