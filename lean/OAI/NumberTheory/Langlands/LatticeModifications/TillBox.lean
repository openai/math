module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Freight
public import OAI.NumberTheory.Langlands.LatticeModifications.Pan

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab Film _root_.Filter _root_.Topology Euler Wall Wall.Ordnance
open scoped CoeffNorm

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}
    {X : A.Rig} {Y : B.Rig}
    {x : b.shelf.Active X} {y : d.shelf.Active Y}

namespace Wall.Ordnance

variable {q : Counter S σ}

def chip (s : q.desk.Script) : Meter q → ℂ :=
  fun m => m.eval s

/-- Bundle of tickets at one geometry. -/
def boxOffice (q : Counter S σ) : Submodule ℂ (Meter q → ℂ) :=
  Submodule.span ℂ {v | ∃ s, q.dir.Eligible s ∧ v = chip s}

lemma chip_mem {s : q.desk.Script} (e : q.dir.Eligible s) : chip s ∈ boxOffice q :=
  Submodule.subset_span ⟨s,e,rfl⟩

namespace Quote.Leg
variable (i : Freighter f x y)

def paidMore : (Meter (b.q X) → ℂ) →ₗ[ℂ] Meter (d.q Y) → ℂ where
  toFun z := z ∘ i.meter
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma chip_more (s) : i.paidMore (chip s) = chip (q := d.q Y) (i.hom.script s) := rfl

lemma paidMore_chip :
    boxOffice (b.q X) ≤ (boxOffice (d.q Y)).comap i.paidMore :=
  Submodule.span_le.mpr (by rintro _ ⟨_,e,rfl⟩; exact chip_mem (i.eligible e))

end Quote.Leg
end Wall.Ordnance

namespace Matinee.Valid
variable {F : Matinee b} (v : F.Valid)

def kiosk (x : b.shelf.Active X) :
    (Meter (b.q X) → ℂ) →ₗ[ℂ] MvPolynomial σ ℂ :=
  (spool F.dim).toLinearMap ∘ₗ LinearMap.pi (fun l => LinearMap.proj (v.meter x 0 l))

lemma chip_kiosk (x : b.shelf.Active X) (s) : v.kiosk x (chip s) = F.showAt X s :=
  runes (degree ..)

lemma at_kiosk (x : b.shelf.Active X) (z l) {u} (h : u ∈ boxOffice (b.q X)) :
    runeAt z l (v.kiosk x u) = u (v.meter x z l) := by
  induction h using Submodule.span_induction with
  | mem s e => obtain ⟨_,_,rfl⟩ := e; rw [chip_kiosk]; rfl
  | zero => simp
  | add a b _ _ ha hb => simp [ha,hb]
  | smul a x _ h => simp [h]

set_option backward.isDefEq.respectTransparency.types false in
lemma tally_kiosk {Y : A.Rig} {y : b.shelf.Active Y}
    (i : Freighter (.refl ..) x y)
    {u} (h : u ∈ boxOffice (b.q X)) :
    v.kiosk y (i.paidMore u) = v.kiosk x u := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [ha,hb]
  | smul a x _ h => simp [h]
  | mem s e =>
    obtain ⟨s,es,rfl⟩ := e
    rw [Quote.Leg.chip_more, chip_kiosk, chip_kiosk]
    refine rune_ext fun l => ?_
    rw [v.reflects y (i.eligible es),v.reflects x es]
    have hd : (Quote.Leg.refl _).hom = .id _ :=
      Counter.Map.deskHom_id (b.quote _ x).healthy
    have w := (v.trusted l).selfBelow (.refl _) i es
    rwa [one_mul,hd,Desk.Hom.script_id] at w

set_option backward.isDefEq.respectTransparency.types false in
lemma pan_kiosk {k} {G : ℕ → Matinee d} (w : ∀ n, (G n).Valid)
    (pan : Pan f.call f.width k F G)
    (i : Freighter f x y)
    {u} (h : u ∈ boxOffice (b.q X)) :
    Tendsto (fun n => watch (.ofRat f.width) ((w n).kiosk y (i.paidMore u)))
      UFrame.omega.f (𝓝 ((k : ℂ) • v.kiosk x u)) := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simpa [smul_add] using ha.add hb
  | smul a x _ h =>
    simp only [map_smul]
    rw [smul_comm]
    exact h.const_smul a
  | mem s e =>
    obtain ⟨s,es,rfl⟩ := e
    simp_rw [Quote.Leg.chip_more, chip_kiosk]
    have hd : (Quote.Leg.refl _).hom = .id _ :=
      Counter.Map.deskHom_id (b.quote _ x).healthy
    have q := pan (.refl _) i es
    rwa [hd,Desk.Hom.script_id] at q

end OAI.NumberTheory.Langlands.LatticeModifications.Matinee.Valid
