/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Dial
public import OAI.NumberTheory.RankCircuits.Spectral.Color

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Cabinet

open Square NSA Growth
open scoped Igneous

set_option synthInstance.maxSize 4096

variable (C : Cabinet)


open EC

namespace Raw
open Spectral
variable {E : Env} (j : Job E) {S : Type}

/-- Unary ratio exposure to sections of degree ≤ 2n. -/
def One (x : S → Grid j.d) (n : ℕ) (u : S → j.K) :=
  ∃ d : ℕ, d ≤ 2*n ∧ ∃ z, Below (cell (j.incl ∘ u))
    (series E.T d z (fun s => (x s).val.up))

def Two (x y : S → Grid j.d) (n m : ℕ) (u : S → j.K) :=
  ∃ d e : ℕ, d ≤ 2*n ∧ e ≤ 2*m ∧ ∃ z w, Below (cell (j.incl ∘ u))
    (series E.T d z (fun s => (x s).val.up) *
      series E.T e w (fun s => (y s).val.up))

abbrev deck (x : S → Grid j.d) (n : ℕ) :=
  column x (Spectral.basic j false) (Spectral.basic j true) n

variable {j} [Finite S]
variable {x y : S → Grid j.d} {n m : ℕ} {u : S → j.K}

theorem One.use (h : One j x n u) : Below (cell (j.incl ∘ u)) (sheets j.incl (deck j x n)) :=
  let ⟨_,d,_,p⟩ := h
  p.trans (column_cover _ (basic_label_ne _) d _)


theorem Two.use (h : Two j x y n m u) :
    Below (cell (j.incl ∘ u)) (sheets j.incl (overlays (deck j x n) (deck j y m))) := by
  obtain ⟨_,_,d,e,_,_,p⟩ := h
  rw [sheets_overlays]
  exact p.trans ((column_cover _ (basic_label_ne _) d _).mul
    (column_cover _ (basic_label_ne _) e _))

end Raw

@[internal] def Unary (x : C.Loop) (n : ℕˢ) (u : C.Line) := ★[j := C.job](Raw.One j x n u)
@[internal] def Binary (x y : C.Loop) (n m : ℕˢ) (u : C.Line) := ★[j := C.job](Raw.Two j x y n m u)

@[internal] private abbrev tickets (n : ℕˢ) := HFin (n+1) ×ᵢ fixed (Fin 2)

@[internal] private def listing (x : C.Loop) (n : ℕˢ) : tickets n ⟶ᵢ C.Line :=
  ★[j := C.job](Raw.deck j x n)

private theorem listed (x : C.Loop) (n : ℕˢ) (i : tickets n) :
    ∃ j ≤ n, C.listing x n i = C.basic x false ^ j ∨
      C.listing x n i = C.basic x false ^ j * C.basic x true := by
  standardize
  rcases i with ⟨j,b⟩
  refine ⟨j.val, by omega,?_⟩
  fin_cases b <;> simp [Raw.deck,Spectral.column,Spectral.overlays]


private theorem tickets_card (n : ℕˢ) :
    (hcard (tickets n) : ℝˢ) = (n+1 : ℝˢ)*2 := by standardize; simp

variable {C} [PlaceAPI]
  {s : Slot} {X : (C.z.X s).Flag} {r g : Scale}
  {x y : C.Loop} {u : C.Line} {n m : ℕˢ}

theorem Rest.unary (h : C.Rest s X r g) (mn : r.Mod n)
    (a : C.Unary x n u) (q : C.Quiet g u) :
    C.fee s X u ≤ₐ[C.G.res r.v]
      C.G.res n * C.fee s X (C.basic x false) + 2 * C.fee s X (C.basic x true) := by
  have t : C.ReadsOf u (C.listing x n) := by
    have b := C.seats; standardize with b a; exact Raw.One.use a
  rw [← add_zero (_ + _), ← mul_zero (2*C.G.res (hcard (tickets n)))]
  let e : tickets n ⟶ᵢ C.Line := ★(fun _ => 1)
  have e1 (i) : e i = 1 := by unfold e; standardize; rfl
  refine h.erode (e:=e) t mn (by rw [tickets_card]; trop)
    (C.quiet_basic _ x false) (C.quiet_basic _ x true) q ?_ ?_ ?_
  · intro i; rw [e1]; exact C.quiet_one
  · intro i
    rw [e1]
    simp only [show ∀ z : C.Line, 1*z = z by standardize; simp,
      show ∀ z : C.Line, z*1 = z by standardize; simp]
    exact C.listed ..
  · intro i; rw [e1,fee_one h.live]; trop


theorem Rest.binary (h : C.Rest s X r g) (mn : r.Mod n) (mm : r.Mod m)
    (a : C.Binary x y n m u) (q : C.Quiet g u) :
    C.fee s X u ≤ₐ[C.G.res r.v]
      C.G.res n * C.fee s X (C.basic x false) + 2 * C.fee s X (C.basic x true) +
      8 * (C.G.res n + 1) * (C.G.res m + 1) *
        (C.G.res m * C.fee s X (C.basic y false) + C.fee s X (C.basic y true)) := by
  let I := tickets n ×ᵢ tickets m
  let e : I ⟶ᵢ C.Line := ★[l := C.listing y m](fun i => l i.2)
  let d : I ⟶ᵢ C.Line :=
    ★[l := C.listing x n,r := C.listing y m](Spectral.overlays l r)
  have de (i) : d i = C.listing x n (ifst i) * e i := by
    unfold d e; standardize; rfl
  have t : C.ReadsOf u d := by
    unfold d; have b := C.seats; standardize with b a; exact Raw.Two.use a
  have gap := h.gap
  have card : (hcard I : ℝˢ) = 4*(n+1)*(m+1) := by unfold I; standardize; simp; ring
  have c : 2*C.G.res (hcard I) = 8*(C.G.res n+1)*(C.G.res m+1) := by
    rw [card]
    repeat' first
      | rw [Scale.res_mul]
      | rw [Scale.res_add]
      | simp
    · ring
    all_goals trop
  have jg (j : ℕˢ) (k : j ≤ m) : g.Mod j := by
    have : (j:ℝˢ) ≤ m := by standardize with k; exact_mod_cast k
    trop
  have ev (i : I) : e i = C.listing y m (isnd i) := by unfold e; standardize; rfl
  rw [← c]
  refine h.erode (e:=e) t mn (by rw [card]; trop)
    (C.quiet_basic _ x false) (C.quiet_basic _ x true) q ?_ ?_ ?_
  · intro i
    rw [ev]
    obtain ⟨j,k,u|u⟩ := C.listed y m (isnd i)
    · rw [u]; exact (C.quiet_basic _ _ _).pow (jg j k)
    · rw [u]; exact ((C.quiet_basic _ _ _).pow (jg j k)).mul (C.quiet_basic _ _ _)
  · intro i
    obtain ⟨j,k,u⟩ := C.listed x n (ifst i)
    rw [de]
    exact ⟨j,k,u.imp (fun t => by rw [t]) (fun t => by rw [t]; standardize; ac_rfl)⟩

  · intro i
    rw [ev]
    obtain ⟨j,k,u⟩ := C.listed y m (isnd i)
    have p := fee_pow (X:=X) h.live (C.quiet_basic _ y false) (by trop) k
    apply AlmostLE.of_le
    rcases u with u|u
    · rw [u]; exact p.trans (le_add_of_nonneg_right (C.nn ..))
    · rw [u]; exact (fee_mul h.live ((C.quiet_basic _ _ _).pow (by trop [jg j k]))
        (C.quiet_basic _ _ _)).trans (add_le_add p le_rfl)
