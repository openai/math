module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Bring
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScaleStamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Interval

/-!
# Comparing measurements across comparisons of high rigs

Compare two books to a joint book. Read on arbitrary sufficiently
refined left, right and joint rigs with meters brought compatibly.
Then the measurements (commercial prices, via those meters)
compare up to a specific discrepancy, depending *only* on the
joint rig and having the global vertical derivative form.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Lab Ordnance Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]

namespace Ordnance

namespace Interval

/-- Discrepancies bound to a counter, as meter functions. -/
def loss (m : Interval) (q : Counter S σ) : Submodule ℂ (Meter q → ℂ) :=
  Submodule.span ℂ {f | ∃ s t, q.dir.Eligible s ∧ q.dir.Eligible t ∧
    m.hears _ s t ∧ f = fun u => u.eval s - m.ratio * u.eval t}

lemma loss_bot {m : Interval} (h : m ≠ wall) (q : Counter S σ) : m.loss q = ⊥ := by
  apply le_bot_iff.mp
  rw [loss,Submodule.span_le]
  rintro _ ⟨s,t,hs,ht,e,rfl⟩
  apply (Submodule.mem_bot ..).mpr
  funext u
  change _ - _ = 0
  cases m with
  | wall => contradiction
  | equal => rw [u.agree hs ht e, ratio,one_mul,sub_self]
  | scale a => rw [u.blend hs ht ht e,ratio]; push_cast; ring

end Interval

variable {ι : Type*} {l : Filter ι}

/-- Taking measurements along a family of high rigs. -/
structure Tour (l : Filter ι) (b : A.ChartBook σ) where
  spot : ι → b.Spot
  high : Tendsto spot l b.season

namespace Tour
variable {b : A.ChartBook σ}


def id (b : A.ChartBook σ) : Tour b.season b :=
  ⟨_root_.id,tendsto_id⟩

variable (p : Tour l b)

def take : b.Prices →ₗ[ℂ] Germ l ℂ := germFollow p.spot p.high

lemma id_take (g : b.Prices) : (id b).take g = g := by
  induction g using Germ.inductionOn; rfl

def To {d : B.ChartBook τ} (w : Tour l d) (f : Chord A σ B τ) :=
  ∀ᶠ i in l, Brings f (p.spot i) (w.spot i)

lemma to_self : p.To p (.refl ..) := Eventually.of_forall fun _ => brings_refl _

variable (m : Interval)

def errors :
    (∀ Y : {X : A.Rig // b.shelf.Active X}, m.loss (b.q Y.val)) →ₗ[ℂ] Germ l ℂ where
  toFun F := (fun i => (F ⟨_,(p.spot i).active⟩).val (p.spot i).meter)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Total permitted discrepancy: comes from the rig alone,
via one permitted discrepancy as meter function there. -/
def loss := LinearMap.range (p.errors m)

lemma loss_bot (h : m ≠ .wall) : p.loss m = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨F,rfl⟩
  have e : F = 0 := by
    funext Y
    have := (F Y).property
    -- Strip subtype.
    exact Subtype.ext ((Submodule.mem_bot ..).mp (show (F Y).val ∈ (⊥ : Submodule ℂ _) from
      (le_of_eq (Interval.loss_bot h _)) this))
  rw [e,map_zero]
  exact Submodule.zero_mem _

end Tour

lemma Interval.batch_loss {q : Counter S σ} {m : Interval}
    {I : Type*} [Fintype I] (a : I → ℂ) (s t : I → q.desk.Script)
    (hs : ∀ i, q.dir.Eligible (s i)) (ht : ∀ i, q.dir.Eligible (t i))
    (e : ∀ i, m.hears _ (s i) (t i)) :
    (fun u : Meter q => (∑ i, a i • u.eval (s i)) -
      m.ratio * ∑ i, a i • u.eval (t i)) ∈ m.loss q := by
  let f (i) (u : Meter q) := u.eval (s i) - m.ratio * u.eval (t i)
  convert (m.loss q).sum_mem (t := Finset.univ) (f := fun i => a i • f i)
    (fun i _ => (m.loss q).smul_mem _ (Submodule.subset_span ⟨_,_,hs i,ht i,e i,rfl⟩)) using 1
  funext u
  rw [Finset.sum_apply,Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply,smul_eq_mul,f]; ring

variable {c : (A.usingLabels B.D).ChartBook σ} {d : B.ChartBook τ}
    {b : B.ChartBook ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : Chord B τ B ρ}
    {m : Interval} {u : (A.usingLabels B.D).Offer σ} {v : B.Offer τ}
    {p : Tour l c} {q : Tour l d} {r : Tour l b}


theorem Duets.loss
    (w : Duets A b f g m u v) (sb : b.Scaffold) (sc : c.Scaffold) (sd : d.Scaffold)
    (hu : u.Valid c) (hv : v.Valid d)
    (eu : AfterFine B.D u.CanTest) (ev : AfterFine B.D v.CanTest)
    (hp : p.To r f) (hq : q.To r g) (z) :
    p.take (u.fare c z) - m.ratio • q.take (v.fare d z) ∈ r.loss m := by
  obtain ⟨k,s,P,a,rfl,x,y,h⟩ := w.paired sb z
  let By (Y) (t : b.shelf.Active Y) (F : m.loss (b.q Y)) :=
    ∃ (i : u.Serve P s 0 f b t) (j : v.Serve P s k g b t),
      ∀ U, F.val U = Offer.plate i a U.eval - m.ratio * Offer.plate j a U.eval
  let F (Y) (t) := Classical.epsilon (By Y t)
  have e : ∀ᶠ Y : B.Rig in atTop, ∀ t, By Y t (F Y t) := by
    filter_upwards [h] with Y w t
    obtain ⟨i,j,h⟩ := w t
    exact Classical.epsilon_spec (p := By Y t) ⟨⟨_,Interval.batch_loss (P.factors s a) _ _
      (fun i' => (i i').eligible) (fun i' => (j i').eligible) h⟩,i,j,fun _ => rfl⟩
  rw [x.printed_germ hu sc eu,y.printed_germ hv sd ev]
  refine ⟨(fun Y => F Y.val Y.property),?_⟩
  refine Germ.coe_eq.mpr (show (fun t => (F _ (r.spot t).active).val (r.spot t).meter) =ᶠ[l]
    fun t => u.printed c P s 0 a (p.spot t) - m.ratio * v.printed d P s k a (q.spot t) from ?_)
  filter_upwards [(ChartBook.high.comp r.high).eventually e,hp,hq,
    p.high.eventually (x.bring_printed (f := f) (d := b) hu sc),
    q.high.eventually (y.bring_printed (f := g) (d := b) hv sd)]
    with t et pt qt xt yt
  obtain ⟨i,j,k⟩ := et (r.spot t).active
  rw [xt _ pt i,yt _ qt j]
  exact k _

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
