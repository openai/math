module

public import OAI.NumberTheory.Langlands.LatticeModifications.Light.Splice
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
import OAI.NumberTheory.Langlands.BUP.SendD

/-! # Families issuing lighted seeds -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab _root_.CategoryTheory Probe DG _root_.Filter

variable {ι σ I : Type} {L : Lab ι}

namespace Scene
variable {A : Scene L} {m : Seal.Mode} {b : ℕ}

theorem Tiny.ioc [Price.InitialAPI]
    (h : A.Tiny m) (a : (A.sec m).P.Bench b)
    {z} (hz : z ∈ L.tube) (x : A.seed.Obj) :
    ((A.sec m).P.price z).Ioc (-1 - (4*b+1)) (1 + (4*b+1)) ((A.gen m).obj x) := by
  obtain ⟨_,hy,k⟩ := h Unit (fun _ => x) one_pos
  have d := (a.disp hy hz).sends.strict (lt_add_one _)
  exact ⟨d.high (k ()).1,d.low (k ()).2⟩

end Scene

namespace Light
variable {G : Graph} {U : UFrame I} [Fintype σ] {d : σ → ℕ}
  {M : I → Metal}

def Arrayed (B : Catalog U L) (j : ∀ i, Light (B.C i) (M i) d)
    (s : Stencil σ ι) (r : ℝ) : Prop :=
  ∀ ⦃w⦄, w ∈ (orthant σ).tube → s.route w ∈ L.tube →
    Marquee B j (s.route w) w r

namespace Arrayed

variable [PackLaw]
  {B : Catalog U L} {j : ∀ i, Light (B.C i) (M i) d}
  {s : Stencil σ ι} {r : ℝ}
  {P : Press B.C} {b : ℕ}
  (h : Arrayed B j s r) (a : B.InPrint b P)
include h a

theorem shines : Shines (pack (B.K P) j) L s (B.print P).P.price r :=
  fun _ hw hz => (h hw hz).glows a hz

theorem spin (c : s.Covers L) :
    Spin (B.K P) j (pack (B.K P) j) :=
  let ⟨_,hw,e⟩ := c L.base_mem
  (h hw (e.symm ▸ L.base_mem)).spin a

theorem illuminate (c : s.Covers L)
    {x : ∀ i, G.Rep (B.C i).Obj}
    {R : Roll G (Line ℚ d) (Metal.pack U M).C.Obj}
    (p : Splice j x R) (k : ∀ v, ∀ᶠ t in probeHigh d, R.live v t)
    (g : ∀ v, B.Band (fun i => (x i).obj v)) :
    (B.K P).Issues x ((B.K P).issue x) ∧
      Draws (pack (B.K P) j) R ((B.K P).issue x) := by
  have := a.stock.ci
  obtain ⟨w,hw,e⟩ := c L.base_mem
  have hz : s.route w ∈ L.tube := e.symm ▸ L.base_mem
  have v := ((h hw hz).repBulk a hz p k g).issues
  exact ⟨v,p.draws (h.spin a c) v⟩

end Arrayed

omit [Fintype σ] in
theorem Spin.diagonal
    {C : DGCat.{0}} [Stable C] {N : Metal}
    {K : BUP U (fun _ => C)}
    {j : Light C N d} {J}
    (a : Spin K (fun _ => j) J)
    {F} (f : K.Exec (fun _ => 𝟙 C) F) :
    F ≫ J = post j (Metal.bup U (fun _ => N)).diagonal := by
  apply (a.after f).unique
  have q := Metal.matchesNow U (fun _ => N)
  have p := (q.exec_diagonal.diag (shape ℚ d)).pre j
  simpa [DMap.diag_id] using p

end Light
end OAI.NumberTheory.Langlands.LatticeModifications
