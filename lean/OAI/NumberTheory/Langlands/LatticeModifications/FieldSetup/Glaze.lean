module

public import OAI.NumberTheory.Langlands.LatticeModifications.StringStep

/-!
# Long collars

Enclose *all* path frames (same tagging) whose residual marker agrees
through a short depth, through any prescribed larger depth. Only logarithmic
cost in degree. This handles sites with arbitrary (nonshallow) tags and has
no hypothesis on cusp height.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Coil Digit Fr

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes}
local notation "P" => ((p : ℕ) : ℝ)

def Dial.zeroHour (d : S.Dial) (b : Option S.clock.Aux) :=
  b.elim (Cursor.base d) d.a₁

namespace Scope.Plate

variable {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
  (X : l.Plate a s)

def resin := ∏ i, X.z i

def paint : ℕ → (FrameC p)ˣ
  | 0 => 1
  | n+1 => X.resin * ft p 1 (paint n) * X.resin

def glaze (d : S.Dial) (b : Option S.clock.Aux) (j : ℝ) (n : ℕ) (u : ℝ) :=
  ft p (after p (d.zeroHour b) (u+j)) (X.paint n)

variable {X}

lemma Realized.resin (hx : X.Realized) : Shellac X.resin (Fintype.card S.clock.Panel) := by
  simpa [Plate.resin] using Shellac.prod hx.shellac Finset.univ

lemma Realized.paint (hx : X.Realized) (n) :
    Shellac (X.paint n) (2 * n * Fintype.card S.clock.Panel) := by
  induction n with
  | zero => rw [Plate.paint,mul_zero,zero_mul]; exact .one

  | succ n ih =>
    have h (m : ℕ) : 2 * (n+1) * m = m + 2*n*m + m := by ring
    rw [h, Plate.paint]
    exact (hx.resin.mul (ih.twist _)).mul hx.resin

lemma Realized.glaze (hx : X.Realized) (d b j n) :
    Lacquer (X.glaze d b j n) (2 * n * Fintype.card S.clock.Panel) :=
  ⟨(step_after_add _ _ _).map (fun k ↦ ft p k (X.paint n)),
    fun _ _ ↦ (hx.paint _).twist _⟩

lemma Realized.vertex_resin (hx : X.Realized) (i t e) :
    Duo t X.resin (X.vertex 0 e) (X.vertex i e) :=
  hx.vertex_duo _ _ (fun _ _ ↦ Finset.mem_univ _) _ _

lemma Realized.aux_resin (hx : X.Realized) (i t) :
    Duo t X.resin 1 (X.aux i) := by
  classical
  rw [Plate.resin, ← Finset.prod_erase_mul _ _ (Finset.mem_univ ((a.arr s).panelEquiv (.inr i)))]
  exact (duo_self ((Shellac.prod hx.shellac _).whole _) _).trans (hx.aux_duo i t)

variable {Y : l.Plate a s} {r : ℝ}

private lemma resin_eq (hz : X.z = Y.z) : X.resin = Y.resin := by
  rw [resin,resin,hz]

private lemma one_turn (hx : X.Realized) (hy : Y.Realized) (hz : X.z = Y.z) {n}
    (h : ∀ e, Duo r (X.paint n) (X.vertex (Fin.last _) e) (Y.vertex (Fin.last _) e))
    (i e) :
    Duo (P*r) (X.paint (n+1)) (X.vertex i e) (Y.vertex i e) := by
  have h₀ := duo_twist (h (l.perm.symm e)) 1
  rw [zpow_one] at h₀
  have h₁ := h₀.both (hx.start _ e).symm (hy.start _ e).symm
  rw [paint]
  exact ((hx.vertex_resin i _ e).symm.trans h₁).trans
    (by rw [resin_eq hz]; exact hy.vertex_resin i _ e)

private lemma many (hx : X.Realized) (hy : Y.Realized) (hz : X.z = Y.z)
    (h : Coset.Close (ideal p r) (X.lat (Fin.last _)) (Y.lat (Fin.last _)))
    {n} (hn : 0 < n) (i e) :
    Duo (P^n*r) (X.paint n) (X.vertex i e) (Y.vertex i e) := by
  induction n,hn using Nat.le_induction generalizing i e with
  | base =>
    rw [pow_one]
    exact one_turn hx hy hz (fun e ↦ by rw [paint,duo_one]; exact h.mate e) _ _
  | succ n hn ih =>
    rw [pow_succ',mul_assoc]
    exact one_turn hx hy hz (ih _) _ _

private lemma auxiliary (hx : X.Realized) (hy : Y.Realized) (hz : X.z = Y.z)
    {n} (hn : 0 < n) (i) :
    Duo r (X.paint n) (X.aux i) (Y.aux i) := by
  obtain _ | n := n
  · omega
  rw [paint]
  exact ((hx.aux_resin i _).symm.trans
    (duo_self (((hx.paint n).twist _).whole _) _)).trans
    (by rw [resin_eq hz]; exact hy.aux_resin i _)


end Scope.Plate

open Real

lemma after_fee {t j r d : ℝ} (p : ℕ) [Fact p.Prime]
    (hd : 0 ≤ d) (h : t * exp (j-r) ≤ d) (u : ℝ) :
    t * exp (-u) ≤ (p : ℝ) ^ after p r (u+j) * d := by
  calc
    _ = exp (-u - (j-r)) * (t * exp (j-r)) := by
      rw [mul_left_comm, ← exp_add, sub_add_cancel]
    _ ≤ exp (-u - (j-r)) * d := by gcongr
    _ ≤ exp ((after p r (u+j) : ℝ) * logP p) * d := by
      gcongr; linarith [after_lt p r (u+j)]
    _ = _ := by rw [mul_comm _ (logP p), exp_mul, exp_logP, rpow_intCast]

namespace Scope.Plate

variable {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
  {X Y : l.Plate a s} {r : ℝ}

lemma padded_glaze (hx : X.Realized) (hy : Y.Realized)
    (hb : ∀ d, Mate d l.Bf 1) (hh : X.h = Y.h) (hz : X.z = Y.z)
    (hr : 0 ≤ r)
    (h : Coset.Close (ideal p r) (X.lat (Fin.last _)) (Y.lat (Fin.last _)))
    {n} (hn : 0 < n) (d : S.Dial) (b) {j t}
    (ht : t * Real.exp (j - d.zeroHour b) ≤ P ^ n * r) :
    Padded t (X.glaze d b j n) (X.path d b j).M (Y.path d b j).M := by
  intro u _
  apply Duo.mono _ (after_fee p (d:=P^n*r) (by positivity) ht u)
  cases b with
  | none =>
    change Duo _ _ (X.mainM d _) (Y.mainM d _)

    have hr' : X.mainRat = Y.mainRat := by rw [mainRat, mainRat, hh]
    rw [mainM, mainM, hr', hz]
    apply Duo.left
    unfold mainAt glaze
    exact duo_twist (duo_combine (hb _) ((hx.paint n).whole _)
      (many hx hy hz h hn _) (many hx hy hz h hn _)) _
  | some i =>
    change Duo _ _ (X.auxM d _ _) (Y.auxM d _ _)
    rw [auxM, auxM, hz]
    apply Duo.left
    unfold auxAt
    split
    · exact duo_twist (auxiliary hx hy hz hn i).dual _
    · exact duo_self (((hx.paint n).twist _).whole _) _


end Scope.Plate
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
