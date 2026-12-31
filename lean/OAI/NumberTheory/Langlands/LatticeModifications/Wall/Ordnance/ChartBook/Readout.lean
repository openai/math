module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Perch
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleRecord

/-!
# Refinance a price

A perching family of meters recovers the price exactly on all sufficiently
high rigs of the family. Uniform in family; thus even for families parametrized
by derivative, etc., so we can read a polynomial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook

open _root_.Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
  {b : A.ChartBook σ}

/-- Used only with `Perch`, prices in the purse. -/
def readout (p : Set b.Spot) (u : b.Prices) : ℂ :=
  Classical.epsilon fun c => ∀ᶠ s in b.season, s ∈ p → recites u s = c

/-- A sufficient highness criterion for reimbursement. -/
def Refundable (u : b.Prices) (X : A.Rig) : Prop :=
  ∀ p : Set b.Spot, Perch p → ∀ x : b.shelf.Active X, ∀ m,
    (⟨X,x,m⟩ : b.Spot) ∈ p → record x u m = readout p u

variable {p : Set b.Spot}

lemma Perch.weigh {s t} (h : Perch p) (hs : s ∈ p) (ht : t ∈ p)
    (i : Freighter (.refl ..) s.active t.active)
    (z : (Freight.localRoute b).ships i)
    {w} (m : w ∈ boxOffice (b.q s.rig)) :
    i.paidMore w t.meter = w s.meter := by
  induction m using Submodule.span_induction with
  | zero => rfl
  | add _ _ _ _ a b =>
      rw [map_add,Pi.add_apply,a,b]; rfl
  | smul _ _ _ a =>
      rw [map_smul,Pi.smul_apply,a]; rfl
  | mem _ l =>
      obtain ⟨_, e, rfl⟩ := l
      exact h.climbs hs ht i z _ e

/-- At all high rigs (uniform in perch), you can read the value on
any meter of the family at that rig. -/
theorem readout_at (g : b.Scaffold) {u : b.Prices} (k : u ∈ b.purse) :
    ∀ᶠ X : A.Rig in atTop, Refundable u X := by
  have c : (Freight.localRoute b).Carries (recites u) (recites u) := by
    rw [← recorded k]; exact k.2
  filter_upwards [c.settles.more] with X e p h x m sm
  have v : ∀ᶠ t in b.season, t ∈ p → recites u t = record x u m := by
    refine (in_season _).mpr ?_
    filter_upwards [e,g.reserved x] with Y et r y n tn
    obtain ⟨i,z⟩ := r y
    change Freighter (.refl ..) x y at i
    have l : record y u = i.paidMore (record x u) := et i z
    exact (congrFun l _).trans (h.weigh sm tn i z (record_mem x u))
  have w : ∀ᶠ t in b.season, t ∈ p → recites u t = readout p u :=
    Classical.epsilon_spec (show ∃ c, ∀ᶠ t in b.season, t ∈ p → recites u t = c from ⟨_,v⟩)
  obtain ⟨t,st,v,w⟩ := (h.frequent.and_eventually (v.and w)).exists
  exact (v st).symm.trans (w st)

open _root_.Topology Film Euler
open scoped CoeffNorm

variable {ι : Type} [Finite ι]

/-- Polynomial answer to a family of queries. Used with `Pays`. -/
def refund (p : (ι → ℂ) → List (ι → ℝ) → Set b.Spot) (u : b.Prices) :
    MvPolynomial ι ℂ :=
  Classical.epsilon fun P => ∀ z l, runeAt z l P = readout (p z l) u

def Pays (p : (ι → ℂ) → List (ι → ℝ) → Set b.Spot) (u : b.Prices) : Prop :=
  ∀ z l, runeAt z l (refund p u) = readout (p z l) u

variable {T : Shape R} {B : Ordnance T} {τ : Type} [Finite τ]
  {d : B.ChartBook τ} {f : Chord A σ B τ}
  {X : A.Rig} {Y : B.Rig} {u : b.Prices}

variable {family : (ι → ℂ) → List (ι → ℝ) → Set b.Spot}
  (hi : Refundable u X)
  (perch : ∀ z l, Perch (family z l)) {x : b.shelf.Active X}
  {m : (ι → ℂ) → List (ι → ℝ) → Meter (b.q X)}
  (mem : ∀ z l, (⟨X,x,m z l⟩ : b.Spot) ∈ family z l)
  {I : Type*} {v : Filter I}

include hi perch mem

private theorem Refundable.restore_aux
    {t : d.Prices} {y : d.shelf.Active Y}
    (w : I → Paper (d.q Y))
    (L : (d.q Y).desk.Poly →ₗ[ℂ] MvPolynomial ι ℂ)
    (ship : (Meter (b.q X) → ℂ) →ₗ[ℂ] Meter (d.q Y) → ℂ)
    (sq : record y t = ship (record x u))
    (ok : boxOffice _ ≤ (boxOffice _).comap ship)
    (earn : ∀ s, (b.q X).dir.Eligible s → ∃ P : MvPolynomial ι ℂ,
      (∀ z l, runeAt z l P = (m z l).eval s) ∧
      Tendsto (fun i => L ((w i).sketch (ship (chip s)))) v (𝓝 P)) :
    Pays family u ∧ Tendsto (fun i => L (checkOut y (w i) t)) v (𝓝 (refund family u)) := by
  have h a (hm : a ∈ boxOffice (b.q X)) : ∃ P : MvPolynomial ι ℂ,
      (∀ z l, runeAt z l P = a (m z l)) ∧
      Tendsto (fun i => L ((w i).sketch (ship a))) v (𝓝 P) := by
    induction hm using Submodule.span_induction with
    | mem _ e =>
        obtain ⟨_,e,rfl⟩ := e
        exact earn _ e
    | zero =>
        refine ⟨0,fun z l => map_zero _,?_⟩
        simp_rw [map_zero, Paper.sketch_zero, map_zero]
        exact tendsto_const_nhds
    | add a b ha hb ea eb =>
        obtain ⟨P,ep,p⟩ := ea
        obtain ⟨Q,eq,q⟩ := eb
        refine ⟨P+Q,fun z l => by rw [map_add,ep,eq]; rfl,?_⟩
        simp_rw [map_add, Paper.sketch_add _ (ok ha) (ok hb), map_add]
        exact p.add q
    | smul c a ha ea =>
        obtain ⟨P,ep,p⟩ := ea
        refine ⟨c • P,fun z l => by rw [map_smul,ep]; rfl,?_⟩
        simp_rw [map_smul, Paper.sketch_smul _ _ (ok ha), map_smul]
        exact tendsto_const_nhds.smul p
  obtain ⟨P,ep,p⟩ := h _ (record_mem x u)
  have value z l := (ep z l).trans (hi _ (perch z l) _ _ (mem z l))
  have pays : Pays family u :=
    Classical.epsilon_spec (p := fun P => ∀ z l, runeAt z l P = readout (family z l) u)
      ⟨_,value⟩
  have eq : refund family u = P := rune_ext fun l => (pays 0 l).trans (value 0 l).symm
  rw [← eq, ← sq] at p
  exact ⟨pays,p⟩

/-- The polynomial answer recovers on paid displays by `checkOut`,
whenever each eligible script earns. -/
theorem Refundable.restore
    (w : I → Paper (b.q X))
    (L : (b.q X).desk.Poly →ₗ[ℂ] MvPolynomial ι ℂ)
    (earn : ∀ s, (b.q X).dir.Eligible s → ∃ P : MvPolynomial ι ℂ,
      (∀ z l, runeAt z l P = (m z l).eval s) ∧
      Tendsto (fun i => L ((w i).read s)) v (𝓝 P)) :
    Pays family u ∧ Tendsto (fun i => L (checkOut x (w i) u)) v (𝓝 (refund family u)) := by
  refine hi.restore_aux perch mem w L .id rfl (fun _ h => h) fun s e => ?_
  simp_rw [LinearMap.id_apply, Paper.sketch_chip _ e]
  exact earn s e

/-- Even after transport to a rig by a record square, the answer is
recovered on lifts' displays if they earn the transported scripts. -/
theorem Refundable.arrive
    {t : d.Prices} {y : d.shelf.Active Y}
    (w : I → Paper (d.q Y))
    (L : (d.q Y).desk.Poly →ₗ[ℂ] MvPolynomial ι ℂ)
    (i : Freighter f x y)
    (sq : record y t = i.paidMore (record x u))
    (earn : ∀ s, (b.q X).dir.Eligible s → ∃ P : MvPolynomial ι ℂ,
      (∀ z l, runeAt z l P = (m z l).eval s) ∧
      Tendsto (fun k => L ((w k).read (i.hom.script s))) v (𝓝 P)) :
    Pays family u ∧ Tendsto (fun k => L (checkOut y (w k) t)) v (𝓝 (refund family u)) := by
  refine hi.restore_aux perch mem w L _ sq i.paidMore_chip fun s e => ?_
  obtain ⟨P,a,b⟩ := earn s e
  refine ⟨P,a,b.congr fun k => ?_⟩
  exact congrArg _ ((w k).sketch_chip (i.eligible e)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook
