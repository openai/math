module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleRecord
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.PaidPlay

/-!
# Auditing a chamber price

An `Invoice` states the actual finite operation at one active rig,
and the price bound. Obtain one by actual activation (`Compact.audit`),
transport it through any valid channel (`Channel.reaudit`).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma Desk.Budget.moreCost {P : Desk} {s j c pay r free dep}
    (h : P.Budget s j c pay r free dep)
    {d n} (hc : c ≤ d) (hn : dep ≤ n) :
    P.Budget s j d pay r free n := by
  induction h generalizing n with
  | leaf b e => exact .leaf (b.mono hc) e
  | cover dom _ _ l r => exact .cover dom (l hn) (r hn)
  | spend e _ _ l r =>
      cases n with
      | zero => omega
      | succ _ => exact .spend e (l (Nat.le_of_succ_le_succ hn)) (r (Nat.le_of_succ_le_succ hn))

lemma Direction.Cheap.moreCost {σ : Type} {L : Lab σ} {d : Direction L} {s t r x}
    (h : d.Cheap s t r x) {u : RateTag} {a : ℝ}
    (j : t.j = u.j) (c : t.c ≤ u.c) (dep : t.dep ≤ u.dep)
    (ha : 0 < a) (le : a ≤ r) :
    d.Cheap s u a x := by
  obtain ⟨p,f,b,k,m⟩ := h.budget
  have g : d.Cheap s u r x :=
    ⟨h.sound,h.pos,h.nn,p,f,by rw [← j]; exact b.moreCost c dep,k,m⟩
  have w := g.smul (div_pos ha h.pos)
  rw [div_mul_cancel₀ _ h.pos.ne'] at w
  exact w.mono (by simpa using h.nn.le_smul ((div_le_one h.pos).mpr le))

namespace Wall.WT

open Lab Film AG Space _root_.Filter Ordnance ChartBook
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {d : Dial S σ} {b : B.ChartBook τ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {a : ℕ} {W : Input S i a} {u : Plan A d i j e W}
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    {f : Chord A σ B τ} {p : Freight (A.alcove d) b f}

structure Allowance (j : ℕ) where
  tag : RateTag
  r : ℝ
  K : ℝ
  order : tag.j = j
  pos : 0 < r
  nonneg : 0 ≤ K

/-- One allowance controls both the activating scripts *and* the whole
menu estimate, uniformly in the menu. -/
structure Allowance.Applies (l : Allowance j) (u : Plan A d i j e W) : Prop where
  cheap : u.offer.q.dir.Cheap u.offer.script l.tag l.r (u.offer.q.dir.old.vec 1)
  rate : u.offer.Rate (A.alcove d) l.tag l.r l.K

lemma Compact.allowance (h : Compact A d i j e) (u : Plan A d i j e W) :
    ∃ l : Allowance j, l.Applies u := by
  obtain ⟨t,r,K,jt,hr,hK,rate⟩ := h.rate u
  obtain ⟨s,a,js,cheap⟩ := u.recipe.issued 1 (orthant_pos.mpr fun _ => zero_lt_one)
  let l : Allowance j :=
    { tag := ⟨j, max t.c s.c, max t.dep s.dep⟩
      r := min r a
      K := K
      order := rfl
      pos := lt_min hr cheap.pos
      nonneg := hK }
  refine ⟨l,.mk ?_ ?_⟩
  · exact cheap.moreCost js (le_max_right ..) (le_max_right ..) l.pos (min_le_right ..)
  intro P k v m
  filter_upwards [rate m] with X g x house z C cap
  exact g house z C fun _ c => cap _ (c.moreCost jt (le_max_left ..)
    (le_max_left ..) l.pos (min_le_left ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open Ordnance ChartBook _root_.Filter Lab Film

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {a : A.ChartBook σ} {b : B.ChartBook τ}
    {X : A.Rig} {Y : B.Rig} {j : ℕ}
    {D : Setting R} {P : D.Batch} {k : Finset ℤ}

/-- A finite invoice at one tester rig.

The sum ranges over the actual menu terms (indices: plaques and sectors).
All scripts have order j, certified budgets at the indicated width.
This invoice is for all coefficient arrays; it records actual prices as
evaluated on *any* meter. In particular it determines:

* Full polynomials in paid prices, via any paper sheet.
* Full polynomials in horizontal prices (matinees).
* Estimates, via the given cap guarantee, with one bound uniform in
  the menu, meter, rig and coefficients.

The caps/boxes for this statement allow an anchor in the closed cone,
such as after adding more width directions elsewhere.
-/
structure Invoice (P : D.Batch) (k : Finset ℤ)
    (l : Allowance j) (x : a.shelf.Active X) (z : σ → ℝ)
    (due : (P.I → ℂ) → a.Prices) (s : P.I × k → (a.q X).desk.Script) : Prop where
  anchor : (orthant σ).NN z
  cheap (n) : (a.q X).dir.Cheap (s n) l.tag l.r ((a.q X).dir.old.vec z)
  redeemable (c) : due c ∈ ripe x
  bill (c) : record x (due c) = ∑ n, P.factors k c n • chip (s n)
  cost (M : Meter (a.q X)) {C} : M.CapAt z l.tag l.r C →
    ∀ c, ‖record x (due c) M‖ ≤ l.K * C * ‖P.step c‖

namespace Invoice

variable {l : Allowance j} {x : a.shelf.Active X} {z : σ → ℝ}
    {due : (P.I → ℂ) → a.Prices} {s : P.I × k → (a.q X).desk.Script}
    (h : Invoice P k l x z due s)
include h

lemma eligible (n) : (a.q X).dir.Eligible (s n) :=
  (h.cheap n).eligible h.anchor

theorem check_out (w : Paper (a.q X)) (c) :
    checkOut x w (due c) = ∑ n, P.factors k c n • w.read (s n) := by
  refine (show ∀ r t : (a.q X).desk.Poly, (∀ L : _ →ₗ[ℂ] ℂ, L r = L t) → r = t from
    fun _ _ g => MvPolynomial.ext _ _ fun m => g (MvPolynomial.lcoeff ℂ m)) _ _ fun L => ?_
  rw [checked,h.bill,Finset.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun _ _ => (L.map_smul _ _).symm

theorem horizontal {F : Matinee a} (v : F.Valid) (c) :
    v.redeem (due c) = ∑ n, P.factors k c n • F.showAt X (s n) := by
  rw [h.redeemable c v,h.bill,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,v.chip_kiosk]

variable {f : Chord A σ B τ} {y : b.shelf.Active Y}

lemma onward (i : Freighter f x y)
    {more : (P.I → ℂ) → b.Prices}
    (redeem : ∀ c, more c ∈ ripe y)
    (recorded : ∀ c, record y (more c) = i.paidMore (record x (due c))) :
    Invoice P k l y (rx f.width z) more (i.hom.script ∘ s) where
  anchor := i.pass.safe.nn h.anchor
  cheap n := (h.cheap n).pass_old i.pass
  redeemable := redeem
  bill c := by
    rw [recorded,h.bill,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,i.chip_more]; rfl
  cost M C cap c := by
    rw [recorded]
    exact h.cost (i.meter M) (fun _ cheap => cap _ (cheap.pass_old i.pass)) c

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Invoice

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open Ordnance ChartBook _root_.Filter Lab Film

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {a : A.ChartBook σ} {b : B.ChartBook τ}
    {X : A.Rig} {Y : B.Rig} {j : ℕ}
    {D : Setting R} {P : D.Batch} {k : Finset ℤ}

lemma extend_high {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] {ι : Type*} {g : Filter ι} {p : ι → U → Prop}
    (h : ∀ u, ∀ᶠ x in g, p x u)
    (sum : ∀ x (n : ℕ) (u : Fin n → U), (∀ i, p x (u i)) →
      ∀ c : Fin n → ℂ, p x (∑ i, c i • u i)) :
    ∀ᶠ x in g, ∀ u, p x u := by
  let B := Module.finBasis ℂ U
  filter_upwards [eventually_all.mpr fun i => h (B i)] with x hx u
  exact B.sum_repr u ▸ sum x _ B hx (B.repr u)

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] {f : Chord A σ B τ}

lemma roll_ripe (s : a.Scaffold) (due : U →ₗ[ℂ] a.Prices)
    (h : ∀ u, due u ∈ a.purse) :
    ∀ᶠ X : A.Rig in atTop, ∀ u, ∀ x : a.shelf.Active X, due u ∈ ripe x := by
  refine extend_high (fun u => ripening s (h u)) ?_
  intro X _ u k c x
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]; exact Submodule.smul_mem _ _ (k i x)


lemma roll_more (sa : a.Scaffold)
    {p : Freight a b f} (pg : p.Good)
    (due : U →ₗ[ℂ] a.Prices) (more : U →ₗ[ℂ] b.Prices)
    (h : ∀ u, due u ∈ a.purse)
    (k : ∀ u, p.Carries (due u) (more u)) :
    ∀ᶠ z : A.Rig × B.Rig in atTop ×ˢ atTop, ∀ u,
      ∀ {x : a.shelf.Active z.1} {y : b.shelf.Active z.2} (i : Freighter f x y),
        p.ships i → record y (more u) = i.paidMore (record x (due u)) := by
  apply extend_high
  · exact fun u => (k u).square sa pg (h u)
  intro z _ u e c x y i hi
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ • ·) (e _ i hi)

end WT

def Setting.Batch.stepLinear {R : Roster} {D : Setting R} (P : D.Batch) :
    (P.I → ℂ) →ₗ[ℂ] D.plaques.simple where
  toFun := P.step
  map_add' _ _ := by simp [step,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [step,mul_smul,Finset.smul_sum]

namespace Ordnance.Offer

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {a : A.ChartBook σ}
    {X : A.Rig} {x : a.shelf.Active X}
    {P : A.D.Batch} {k : Finset ℤ} {v : ℤ} {u : A.Offer σ}

def ticketPrice (t : u.House P k v a x) :
    (P.I → ℂ) →ₗ[ℂ] Meter (a.q X) → ℂ where
  toFun := tickets t
  map_add' _ _ := by
    simp only [tickets,plate,Setting.Batch.factors,Pi.add_apply,add_mul,add_smul,
      Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp [tickets,plate,Setting.Batch.factors,mul_assoc,mul_smul,Finset.smul_sum]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Offer

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open Lab Film AG Space _root_.Filter Ordnance ChartBook
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {d : Dial S σ} {b : B.ChartBook τ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {a : ℕ} {W : Input S i a} {u : Plan A d i j e W}
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    {f : Chord A σ B τ} {p : Freight (A.alcove d) b f}


variable {P : A.D.Batch} {k : Finset ℤ} {v : ℤ} {l : Allowance j}

private def Plan.due (_ : Plan A d i j e W) (P : A.D.Batch) :=
  measure A d i j e ∘ₗ MarkCH.inject A.D.stepRep W ∘ₗ P.stepLinear

variable (h : Compact A d i j e) (g : (A.alcove d).Scaffold)
include h

private lemma billed (m : u.offer.Menu P k v) :
    ∀ᶠ X : A.Rig in atTop, ∀ c,
      ∀ {x : (A.alcove d).shelf.Active X} (t : u.offer.House P k v _ x),
        record x (u.due P c) = Offer.ticketPrice t c := by
  apply extend_high
  · intro c
    exact h.tickets u m c (recorded (h.purse_inject W _))
  intro X _ z e c x t
  simp only [map_sum,map_smul,e _ t]

include g
theorem Compact.house_invoice (a : l.Applies u) (m : u.offer.Menu P k v) :
    ∀ᶠ X : A.Rig in atTop,
      ∀ {x : (A.alcove d).shelf.Active X} (t : u.offer.House P k v _ x),
        Invoice P k l x 1 (fun c => measure A d i j e
          (MarkCH.inject A.D.stepRep W (P.step c))) (fun n => (t n).load) := by
  filter_upwards [roll_ripe g (u.due P) (fun _ => h.purse_inject W _),
    billed h m,a.rate m] with X hr e k x t
  refine ⟨orthant_nn.mpr fun _ => zero_le_one,
    u.cheap a.cheap t,fun c => hr c x,fun c => e c t,?_⟩
  intro M C cap c
  change ‖record x (u.due P c) M‖ ≤ _
  rw [e c t]
  change ‖Offer.tickets t c M‖ ≤ _
  rw [Offer.tickets_apply]
  exact k t M C cap c

/-- Activating every term: use any legitimate play of the geometric
pullbacks. Obtain invoices for the measurement at every high rig.
Use `Compact.allowance` (before choosing the menu). -/
theorem Compact.audit [ScanAPI R] (body : A.Body)
    (a : l.Applies u) (m : u.offer.Menu P k v) :
    ∀ᶠ X : A.Rig in atTop, ∃ x : (A.alcove d).shelf.Active X,
      Nonempty (u.Play P k v X) ∧
        ∀ p : u.Play P k v X, ∃ r : ∀ n, (p.map n).Good,
          Invoice P k l x 1
            (fun c => measure A d i j e (MarkCH.inject A.D.stepRep W (P.step c)))
            (fun n => p.script ((A.alcove d).quote X x).healthy n (r n)) := by
  filter_upwards [h.active,h.cooks u m,h.house_invoice g a m] with X x house e
  obtain ⟨t⟩ := house x
  refine ⟨x,u.play t,fun p => ⟨fun n => p.pull body t n,?_⟩⟩
  simp only [p.load body t]
  exact e t

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open Lab Film AG Space _root_.Filter Ordnance ChartBook
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {d : Dial S σ} {b : B.ChartBook τ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {a : ℕ} {W : Input S i a} {u : Plan A d i j e W}
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    {f : Chord A σ B τ} {p : Freight (A.alcove d) b f}


namespace Channel

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (h : Channel p i j e)
include h

theorem square (z) :
    ∀ᶠ q : A.Rig × B.Rig in atTop ×ˢ atTop,
      ∀ {x : (A.alcove d).shelf.Active q.1} {y : b.shelf.Active q.2}
      (w : Freighter f x y), p.ships w →
      record y (shipped p i j e z) = w.paidMore (record x (measure A d i j e z)) :=
  (h.compact.shipped h.sa h.pg z).square h.sa h.pg (h.compact.purse z)

/-- Invoices carry over to the destination. Use e.g. with
`Compact.audit` and `Channel.pg.launch`. -/
theorem reaudit (P : A.D.Batch) (W : Input S i a) :
    ∀ᶠ q : A.Rig × B.Rig in atTop ×ˢ atTop,
    ∀ {x : (A.alcove d).shelf.Active q.1} {y : b.shelf.Active q.2}
      (w : Freighter f x y), p.ships w →
    ∀ {k j'} {l : Allowance j'} {z s},
      Invoice P k l x z
        (fun c => measure A d i j e (MarkCH.inject A.D.stepRep W (P.step c))) s →
      Invoice P k l y (rx f.width z)
        (fun c => shipped p i j e (MarkCH.inject A.D.stepRep W (P.step c)))
        (w.hom.script ∘ s) := by
  let price := MarkCH.inject A.D.stepRep W ∘ₗ P.stepLinear
  let due := measure A d i j e ∘ₗ price
  let more := shipped p i j e ∘ₗ price
  filter_upwards [tendsto_snd.eventually (roll_ripe h.sb more fun _ => h.sent _),
    roll_more h.sa h.pg due more (fun _ => h.compact.purse _) (fun _ => h.compact.shipped h.sa h.pg _)]
    with q ripe recd x y w g k _ l z s inv
  exact inv.onward w (fun c => ripe c y) (fun c => recd c w g)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Channel
