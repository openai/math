module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Grill

/-! # Emit paired coupons -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open AG Wall Worth Filter _root_.Topology ClockData.PeakWidth

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Mask S} (σ : Summit t Ω)

open Pillar

lemma ticket_add (n j j' f g a) :
    σ.ticket n (j+j') (f+g) a = σ.ticket n j f a + σ.ticket n j' g a := by
  funext x
  simp only [ticket,Airspace.reading,Function.comp_apply,Pi.add_apply]
  split
  · rw [add_mul,add_add_add_comm]
  exact (add_zero _).symm

variable {σ} {m : σ.F.I} {d e : VDivR (σ.X m).farm.param} {f g : σ.O.Fee}
  {G : EPicR (σ.X m).farm.special.gd}

lemma Rep.stacked (x : σ.Rep m d f) (y : σ.Rep m e g) :
    σ.Rep m (d+e) (f+g) :=
  (map_add _ d e).trans (congrArg₂ (· + ·) x y)

lemma Covers.stacked {x y a b} (d' : σ.Covers m G x d a) (e' : σ.Covers m G y e b) :
    σ.Covers m G (x+y) (d+e) (a+b) := by
  unfold Covers
  rw [map_add,map_add,add_smul,add_sub_add_comm,add_sub_add_comm]
  exact (σ.X m).farm.special.gd.weak.add_mem d' e'

variable [Vent] [Roofs]

variable (σ) in
def Strip (m : σ.F.I) (n : ℕ) (j w : ℝ) (d : (σ.hall m).Fees) (f : σ.O.Fee) : Prop :=
  σ.Pearl m n j d f ∧
  σ.Pearl m n j (d + t.air.flat (σ.hall m) w) (addC f w)

end OAI.NumberTheory.Langlands.LatticeModifications.Summit

namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set PIT Custodian Supply Wall Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {s : Spire l}
  {u : EaglePath s} {Ω : Mask S}
  {K : LabelKit} {R : RateAtlas K}
  {I : Type} {M : Machine I} {lm : Lamps M} {h : Holders lm} {b : Books h.gears}
  {H : Fleet R p} {t : Terrain l y}

namespace Studio
variable [Vent]
  {σ : Summit u Ω} {k : Crown u.D}
  {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {paint : Paint S r} {z : Booklet h b s.Pair}
  (st : Studio σ k P r D paint z)

open Summit

variable [Roofs]

include st in
lemma strips [law : VentLaw] {m d f} (rep : σ.Rep m d f) {j} (pj : 0 < j)
    (hf : f ∈ σ.O.costs) (w) :
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 j,
      σ.Strip m q.1 q.2 w d f := by
  have h : σ.O.Sound := st.turn.valid.usable.sound
  have hh := h.shift_mem hf w
  obtain ⟨a,_,ha⟩ := h.bounded hh
  obtain ⟨b,_,hb⟩ := h.bounded (σ.O.costs.neg_mem hh)
  have bd : ∀ x, |addC f w x| ≤ max a b :=
    fun x => abs_le.mpr ⟨neg_le.mp ((hb x).trans (le_max_right ..)),
      (ha x).trans (le_max_left ..)⟩
  filter_upwards [st.pearls pj hf,st.sound.pearls pj bd] with q lo hi
  have p := lo m d rep
  refine ⟨p,hi.2 m _ ?_⟩
  intro z x L R hx
  rw [map_add,p.inks z x L R hx,p.radiant.toCard.survey_flat _ _ hx]
  rfl

variable {m : σ.F.I} {n : ℕ} {j w : ℝ} {d : (σ.hall m).Fees} {f : σ.O.Fee}
variable (n j w f) in
def Issued (_st : Studio σ k P r D paint z) (a : Mask S) (i : I) (B : Badges) : Prop :=
  Passenger P r D z i B ∧
  (reg D z i B).crate.Room (σ.ticket n j f a) ∧
  (reg D z i B).crate.Room (σ.ticket n j (addC f w) a)

lemma issued (c : σ.Strip m n j w d f) (a) :
    ∀ᶠ i in r.U.f, ∀ B, ok r D i B → st.Issued n j w f a i B := by
  filter_upwards [st.passengers,st.room c.1 a,st.room c.2 a] with i x lo hi B h
  exact ⟨x B h,lo B h,hi B h⟩

namespace Grill

open Summit
variable {st} {i : I} (g : Grill st i)

omit [Roofs] in
lemma active :
    σ.ticket g.n j f g.a + g.w • g.act = σ.ticket g.n j (addC f g.w) g.a := by
  funext x
  simp only [ticket,Airspace.reading,Function.comp_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,act]
  split
  · rename_i hx
    change u.air.holds g.n (Ω ⊓ g.a) x at hx
    rw [ite_eq_left hx,mul_one,add_assoc]
    rfl
  rename_i hx
  change ¬u.air.holds g.n (Ω ⊓ g.a) x at hx
  rw [ite_eq_right hx,mul_zero,add_zero]

def pairing {d} (c : σ.Strip g.m g.n j g.w d f)
    {B} (ride : st.Issued g.n j g.w f g.a i B) {ap} (pos : 0 < ap)
    (pay : σ.Covers g.m g.G (paint (r.here B.width,j)) d ap) :
    g.Pairing B (σ.ticket g.n j f g.a) ap where
  y := ride.1
  j := j
  d := d + u.air.flat (σ.hall g.m) g.w
  f := addC f g.w
  high := c.2
  pay := by
    have eq : (σ.X g.m).farm.cl (u.air.flat (σ.hall g.m) g.w) = 0 :=
      u.air.cl_flat (σ.hall g.m) g.w
    unfold Covers
    rw [map_add,eq,add_zero]
    exact pay
  pos := pos
  range := ride.2.1
  room := by rw [g.active]; exact ride.2.2
  match_fee := g.active

end Grill
end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
