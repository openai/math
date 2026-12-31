module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Pearl
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio

/-!
# Lit tickets in the studio
-/

@[expose] public noncomputable section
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

variable {i : I} {A : Badges} (x : Passenger P r D z i A)

variable [Roofs]
  {m : σ.F.I} {n : ℕ} {j : ℝ} {d : (σ.hall m).Fees} {f : σ.O.Fee}

lemma bid (c : σ.Pearl m n j d f) (a) :
    (st.office x).bid (σ.hall m) n (Ω ⊓ a) j d = x.roof (σ.ticket n j f a) :=
  x.bid (k := Ω ⊓ a) (fun _ hk => hk.1) c.radiant.toBright c.inks

lemma asks {G p} (c : σ.Pearl m n j d f)
    (pay : σ.Covers m G (paint (r.here A.width,j)) d p) :
    (σ.till m G).Ask n p (st.office x).weights j d 0 := by
  nth_rw 1 [← st.turn.ap (r.here A.width) j]
  exact pay.asks (st.restores x j) (by rw [st.turn.ap]; exact c.radiant.toBright)

include st

lemma room (c : σ.Pearl m n j d f) (a) :
    ∀ᶠ i in r.U.f, ∀ A, ok r D i A →
      (reg D z i A).crate.Room (σ.ticket n j f a) :=
  (st.deep (mul_pos c.pos (c.radiant.valid.depth_pos _)).le).mono fun _ u A ok =>
    ⟨fun _ => (c.range ..).1,_,u A ok,fun _ => (c.range ..).2⟩

variable [law : VentLaw]
include law

lemma pearls (pj : 0 < j) (hf : f ∈ σ.O.costs) :
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 j,
      ∀ i d, σ.Rep i d f → σ.Pearl i q.1 q.2 d f := by
  have h : σ.O.Sound := st.turn.valid.usable.sound
  obtain ⟨a,_,ha⟩ := h.bounded hf
  obtain ⟨b,_,hb⟩ := h.bounded (σ.O.costs.neg_mem hf)
  have bd : ∀ x, |f x| ≤ max a b :=
    fun x => abs_le.mpr ⟨neg_le.mp ((hb x).trans (le_max_right ..)),
      (ha x).trans (le_max_left ..)⟩
  filter_upwards [st.sound.pearls pj bd] with q make i d rep
  exact make.2 i d (rep.inks st.reads make.1)

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
