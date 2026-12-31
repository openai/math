module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee.Fees
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.RecordWard
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Facet
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Torch
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Page
import OAI.NumberTheory.Langlands.AFBasic

/-! # Width obstruction at a polarized fruit -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee

open CategoryTheory.Langlands

open Recording Fock Obstruction
open scoped Ac

variable {C M D E : Ac.{0}} [Abel C] [Abel M] [Abel E]
  [Tensor C] [Tensor D] {A : Auditorium C M}
  {J K I L : Type} {R : Reed E} {W : Facet A R J}
  {T : E}

def look (f : TFun C D) (W : Facet A R J) (x : J → Bool) : AF E D :=
  ((W.roll x).seq A.w.see).seq f.toAF

def booth (f : TFun C D) (g : W.Pair T) (ξ : I → J → Bool) : Room I D :=
  ⟨fun i => f (g.left (ξ i)), fun _ => f (A.w.see g.right)⟩

def seat (f : TFun C D) (g : W.Pair T) (ξ : I → J → Bool) (i j : I) :
    IsoA (look f W (ξ i) T) ((booth f g ξ).pair i j) :=
  (f.iso ((A.w.see.iso (g.u (ξ i))).trans (A.w.over _ _))).trans (f.mul _ _).symm

section
private lemma twice {C D E : Ac.{0}} {X : C} {Y : D} {Z : E}
    (P : Layers X L) (F : AF C D) (G : AF D E) (u : IsoA (F X) Y) (v : IsoA (G Y) Z) :
    (((P.map F).move u).map G).move v = (P.map (F.seq G)).move ((G.iso u).trans v) := by
  unfold Layers.move Layers.map
  simp [AF.map_seq]

private lemma desk_eq (f : TFun C D) (g : W.Pair T) (P : Layers T L)
    (ξ : I → J → Bool) :
    ((g.reader P).script K ξ).desk.roomPairsVia f = fun i j =>
      (P.map (look f W (ξ i.1))).move (seat f g (fun z => ξ z.1) i j) := by
  funext i j
  change (((((P.map (W.roll (ξ i.1))).move _).map _).move _).map f.toAF).move (f.mul _ _).symm = _
  rw [twice P, twice]; rfl

end

variable [Abel D] [Measured D] {S : Type} [Fintype S]

/-- PP tests upon request at each assignment of corners to positions. -/
def Access (f : TFun C D) (g : W.Pair T) (frame : Frame T S)
    (code : Set (S → Bool)) (m : ℕ) (η : ℝ) (B k : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] (ξ : X → J → Bool),
    Requests (fun i j => frame.on (look f W (ξ i)) (seat f g ξ i j)) code m η B k

variable [HasDeskWidth] [TensorExact C] [TensorMeasured D] [QLinear D]
  [LengthComplete D] [Flex D] [Fintype J]

lemma fruit_obstruction (upper : WidthBound)
    {f : TFun C D} (ex : f.Exact) (rank : ∀ X, len D (f X) = A.r X)
    {H : ℝ} {b : ℕ} (seed : Stock f.toAF b H)
    [LinearOrder S] {frame : Frame T S} {code : Set (S → Bool)}
    {m B n : ℕ} {η u w M' gain cost c N trim : ℝ}
    (ward : PolarOrder frame code R.r M' u m η B w)
    {read : Label S → E → ℝ}
    (fruit : Fruit R frame read gain cost)
    (mass : ∀ l X, |read l X| ≤ R.mass X)
    (pos : 0 < R.r T)
    (mean : |R.deg T / R.r T| ≤ 16)
    {g : W.Pair T} (access : Access f g frame code m η B (bits n))
    (hc : 0 < c) (hu : 0 < u)
    (tilts : ∀ l, W.Tilts (read l) c (δcube n (Fintype.card J)))
    {q : Params} (fit : Fits H u M' w c gain cost (R.r T) n (Fintype.card J) q b N trim) :
    False := by
  obtain ⟨P,torch,v,h⟩ := fruit N fit.aperture
  obtain ⟨book,t,hb,ht,hp⟩ :=
    g.valid v torch hc mass (fun l => fit.tilt.symm ▸ tilts l) pos mean
      ((by norm_num : (0:ℝ) ≤ 128).trans fit.aperture) fit.base fit.slope
      fit.valid.δ_pos.le fit.cheap fit.signal
  obtain ⟨k,hk⟩ := fit.k
  refine reject upper A.good ex rank seed fit.valid fit.tiny (Fin k) (by rwa [Fintype.card_fin])
    fit.rows_eq hb ht hp ?_ fit.gap fit.upper ?_
  · positivity
  intro ξ ha μ good
  rw [desk_eq]
  exact ward fit.trim_nn (h trim fit.fruit) fit.toll_nn fit.bits_le
    (by positivity) fit.scale good ha _
    (fun _ _ => ((W.exact _).seq A.good.see_exact).seq ex)
    (fun _ _ _ => (rank _).trans ((A.r_see _).trans (W.rank ..)))
    _ (access (fun z : Places b × Fin k => ξ z.1))

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee
