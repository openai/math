module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Scan
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Glue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Pane
variable {K : Type} [Field K] [NumberField K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {ι : Type} [Fintype ι]

def digit (p : Nat.Primes) (n : ℕ) {ι : Type} (x : ι → ℤ) (i : ι) :
    ZMod (p.val ^ n) := x i

namespace Scanner
variable {g : Mesh p} (M : Scanner g P S)

variable {h : ℝ}

def pad (n : ℕ) (ι) : Panel g P ι := ({ M with k := n }).floor ι

lemma hit_pad {n : ℕ} (hn : n ≤ M.k) {w : World S p α} {x : α → ι → ℤ}
    (k : M.Reads h w x (M.pad n ι)) (j : ι) :
    w.Hit (bandLabel M.E (Mesh.shell p) n) 0 h (fun a => x a j) := by
  classical
  refine g.hit_shell (fun i => ?_)
  let e : ι → P.R := Pi.single j (1 : P.R)
  have mem : (p.val : P.R)^(M.k-n) • e ∈ (M.pane i).dual (M.pad n ι i) := by
    intro y hy
    rw [smul_dotProduct, single_dotProduct, one_mul]
    have m : y j ∈ box ((p.val : P.R)^n) (P.u^M.d i) := mem_lanes.mp hy j
    rw [box_comm] at m
    have t := mul_box ((p.val : P.R)^(M.k-n)) m
    rw [← pow_add, Nat.sub_add_cancel hn, box_comm] at t
    exact t
  have d := (M.ray i).heard.mp (k i mem)
  rw [tone_smul,map_pow,map_natCast,hit_p_pow] at d

  rw [show (M.ray i).label.k - (M.k-n) = n from show M.k - (M.k-n) = n by omega,
    show P.tone x e = (fun a => (x a j : Ainf p)) by funext; simp [tone,e]] at d
  exact d

variable {F : Type} [Field F] [NumberField F] {G : Setup F S}
  {C : Ctx G.flow} {v : FinEmb F p}

variable [Flow.Laws G.flow] [Probing G]

lemma pad_free (fit : M.Fits h) (hs : 0 ≤ h) (x : C.Ω → ι → ℤ)
    {n} (hn : n ≤ M.k) :
    Pays C v (M.scan h x (M.pad n ι)) (Test.exact h (digit p n ∘ x)) 0 := by
  obtain ⟨w,att⟩ := attest C v (M.scan h x (M.pad n ι))
  have heard := M.hit_pad hn ((M.checks fit x _).forces_self att)
  let t (j) : Sheet S p C.Ω := .exact h (fun a => digit p n (x a) j)
  refine Pays.smaller (Pays.gratis (f := t) (fun j z => ?_) Finset.univ) ?_
  · rw [add_zero]
    exact att.add_digit z h M.E (Mesh.shell p) n (fun a => x a j)
      (one_mul _) hs (by simpa only [sub_zero] using heard j)
  · exact Test.exact_le.mpr (fun _ _ ag => funext fun j => ag.eq (Test.le_total t j))

lemma digit_price (fit : M.Fits h) (hs : 0 ≤ h) (x : C.Ω → ι → ℤ) {X}
    (hx : M.floor ι ≤ X) :
    Pays C v (M.scan h x X) (Test.exact h (digit p M.k ∘ x))
      (∑ i, (g.cell i).mu * P.len (M.floor ι i) (X i)) :=
  (M.tune fit x le_rfl hx).then_free (M.pad_free fit hs x le_rfl)


omit [Flow.Laws G.flow] [Probing G] in
lemma budget {X} (hx : M.floor ι ≤ X) :
    (∑ i, (g.cell i).mu * P.len (M.floor ι i) (X i)) =
    (∑ i, (g.cell i).mu * P.len (M.floor ι i) ⊤) -
    (∑ i, (g.cell i).mu * P.len (X i) ⊤) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_add]
  exact congrArg (fun z => (g.cell i).mu * z)
    (P.len_add ((M.pane i).finite le_rfl ⊤) (hx i) le_top)

lemma rebate (x : Desk G α) (f : x.ctx.Ω → ι → ℤ) (fit : M.Fits h) (hs : 0 ≤ h)
    {X} (hx : M.floor ι ≤ X) (read : M.Reads h (x.world ⟨p,v⟩) f X) :
    Pays x.ctx v 0 (Test.exact h (digit p M.k ∘ f))
      ((∑ i, (g.cell i).mu * P.len (M.floor ι i) ⊤) -
       (∑ i, (g.cell i).mu * P.len (X i) ⊤)) := by
  have free := (M.checks (C := x.ctx) (v := v) fit f X).free (Probing.single x _) read
  rw [← M.budget hx]
  exact free.after_free (M.digit_price fit hs f hx)

end Scanner
end OAI.NumberTheory.RankCircuits.WPrism
