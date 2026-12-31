module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gloss
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg

/-!
# Differentiating a stamp's prices
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab

lemma rune_smul {ι : Type} [Finite ι] (l : List (ι → ℝ)) (a : ℝ) :
    rune (l.map (a • ·)) = (a:ℂ)^l.length • rune l := by
  induction l with
  | nil => simp [rune]
  | cons x l i =>
    change Euler.dir (rc (a • x)) * rune _ = (a:ℂ)^(l.length+1) •
      (Euler.dir (rc x) * rune l)
    have e : rc (a • x) = (a:ℂ) • rc x := by ext; simp [Lab.rc]
    rw [i,e,map_smul,pow_succ,mul_smul,smul_mul_assoc,mul_smul_comm]
    exact smul_comm _ _ _

namespace Desk
variable {P : Desk} {s : P.Script}

lemma Sound.paid_scaleGloss (h : P.Sound s) (l m : List (P.ι → ℝ)) {z : ℂ}
    (hz : rune m = z • rune l) :
    P.Blend (P.scaleGloss m s) (P.scaleGloss l s) (z-1) (P.scaleGloss l s) := by
  intro d e g _ _ _ i j k
  obtain ⟨a,hi,rfl⟩ := of_scaleGloss _ i
  obtain ⟨b,hj,rfl⟩ := of_scaleGloss _ j
  obtain ⟨c,hk,rfl⟩ := of_scaleGloss _ k
  have x : P.ZeroOn [d,e,g] _ := (h.overlap hi hj).larger (by simp)
  have y : P.ZeroOn [d,e,g] _ := (h.overlap hi hk).larger (by simp)
  convert ((x.add (y.smul (z-1))).mul (rune l)) using 1
  rw [hz]
  rw [mul_add,mul_sub,mul_smul_comm,mul_sub,smul_mul_assoc]
  module

end Desk


namespace Direction
variable {σ τ : Type} {L : Lab σ} {M : Lab τ}

def scaleGloss (d : Direction L) (l : List (σ → ℝ)) :=
  d.desk.scaleGloss (l.map d.old.vec)

theorem Pass.scaleGloss {d : Direction L} {e : Direction M} {p f}
    (h : d.Pass e p f) (l) (s) :
    f.script (d.scaleGloss l s) = e.scaleGloss (l.map p.vec) (f.script s) := by
  rw [Direction.scaleGloss,Direction.scaleGloss,Desk.Hom.scaleGloss,List.map_map,List.map_map]
  have e : f.route.vec ∘ d.old.vec = e.old.vec ∘ p.vec := by
    funext x; exact congrArg (fun z => z.vec x) h.through
  rw [e]

end Direction

def Tariff.after (T : Tariff) (n : ℕ) : Tariff where
  rate t := T.rate {t with j := t.j + n}
  nonneg _ := T.nonneg _

namespace Wall
open Ordnance

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

namespace Ordnance.ChartBook
variable {A : Ordnance S} {b : A.ChartBook σ}

def scaleGloss (b : A.ChartBook σ) (l : List (σ → ℝ)) (μ : b.Stamp) : b.Stamp :=
  fun x s => μ x ((b.q x).dir.scaleGloss l s)

variable {μ : b.Stamp}

lemma scaleGloss_affords {T : Tariff} {y m} (v : μ.Valid)
    (h : μ.Affords T y m)
    (l : List (σ → ℝ)) {a : ℝ} (p : 0 < a)
    (f : ∀ x ∈ l, (orthant σ).Fits (a • x) y) :
    (b.scaleGloss l μ).Affords (T.after l.length) y (m / a ^ l.length) := by
  refine ⟨h.nn,div_nonneg h.nonneg (by positivity), ?_⟩
  intro i e s t r c
  let d := (b.shelf.q i).dir
  have rpos := c.pos
  have nn : (orthant σ).NN y := orthant_nn.mpr h.nn
  let L := l.map d.old.vec
  let k := L.map ((a/r) • ·)
  have cheap := c.scaleGloss k (by
    intro x hx
    obtain ⟨_,z,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,u,rfl⟩ := List.mem_map.mp z
    rw [← mul_smul,mul_div_cancel₀ _ rpos.ne',← map_smul]
    exact e.healthy.valid.safe.fits (f _ u))
  have g := (c.eligible nn).scaleGloss e.healthy.valid l
  have bnd := h.bound e cheap
  have eq : μ i (d.desk.scaleGloss k s) =
      ((a/r:ℝ):ℂ)^L.length * μ i (d.desk.scaleGloss L s) := by
    rw [v.blend e (cheap.eligible nn) g g (c.sound.paid_scaleGloss L k (rune_smul L (a/r)))]
    change μ i (d.desk.scaleGloss L s) + _ = _
    ring

  erw [eq, norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg p.le rpos.le)] at bnd
  rw [show L.length = l.length by simp [L], show k.length = l.length by simp [k,L]] at bnd
  apply le_of_mul_le_mul_left _ (show 0 < (a/r) ^ l.length by positivity)
  refine bnd.trans_eq ?_
  simp only [Tariff.bill,Tariff.after,div_pow,pow_add]
  field_simp

lemma scaleGloss_calm (h : μ.Calm) (l) : (b.scaleGloss l μ).Calm where
  cong e _ _ hs ht k :=
    h.cong e (hs.scaleGloss e.healthy.valid l) (ht.scaleGloss e.healthy.valid l) (k.scaleGloss _)

lemma FromBelow.scaleGloss {R' : Roster} {T : Shape R'} {B : Ordnance T}
    {τ : Type} [Finite τ] {c : B.ChartBook τ} {r f z ν}
    (h : b.FromBelow c r f z μ ν) (l : List (σ → ℝ)) :
    b.FromBelow c r f z (b.scaleGloss l μ) (c.scaleGloss (l.map (Route.ofRat f).vec) ν) := by
  intro p x y hx hy i j s e
  have q := h i j (s := p.q.dir.scaleGloss l s) (e.scaleGloss p.healthy.valid l)
  rw [i.pass.scaleGloss,j.pass.scaleGloss,Route.ofRat_id] at q
  rw [show l.map (Route.id _).vec = l from List.map_id l] at q; exact q


lemma Trusted.scaleGloss (h : b.Trusted μ) (l) : b.Trusted (b.scaleGloss l μ) := by
  have s := h.selfBelow.scaleGloss l
  rw [Route.ofRat_id, show l.map (Route.id _).vec = l from List.map_id l] at s
  refine
   { selfBelow := s
     blend := by
       intro _ e _ _ _ _ u v w k
       exact h.blend e (u.scaleGloss e.healthy.valid l) (v.scaleGloss e.healthy.valid l)
         (w.scaleGloss e.healthy.valid l) (k.scaleGloss _)
     rise := by
       intro _ _ x y _ r g _ u
       exact (s.compared x y r g u).trans (one_mul _)
     affords := ?_ }
  obtain ⟨_,y,_,p,v⟩ := h.affords
  obtain ⟨a,ha,k⟩ := compact_fits l.finite_toSet.isCompact
    (isCompact_singleton (x := y)) (L := orthant σ) (by simpa using p)
  refine ⟨_,_,_,p,scaleGloss_affords h.toValid v l (inv_pos.mpr ha) ?_⟩
  intro x hx
  simpa only [inv_smul_smul₀ ha.ne'] using (k x hx y rfl).smul (inv_nonneg.mpr ha.le)

end Ordnance.ChartBook
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
