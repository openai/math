module

public import OAI.NumberTheory.Langlands.LatticeModifications.Batch
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Transmit

/-! Simultaneous relay and silver from batch. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Batch

open PointJob

variable [GenericKit.{0}] {I : Type} {U : UFrame I} {j η : ℝ}

section Generic
variable {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {a w : ∀ i, FB (C i)}

structure Keep (U : UFrame I) (P : PointJob C a) (Q : PointJob C w) (j η : ℝ) : Prop where
  silver : P.Silver U j η
  rent : Q.r = P.r
  sensor : ∃ K, Q.Small U j K η ∧ Q.Captures U j K η
  leak : ∃ l : ∀ i, Leak (w i), ∀ {D R}, P.RawQuote U D j R → Q.NetQuote U l D j R

variable [Serre.Available.{0}] {A W : I → Type} {c : Capsule C A} {g : Capsule C W}
  {L : Lease c} {M : Lease g} {hc : g.Valid U}

lemma Keep.relay (k : Keep U L.job M.job j η)
    (roof : ∀ v : Viewport U, v.Macro → M.Roof hc v)
    (pay : ∀ v : Viewport U, v.Macro → ∀ d > 0, M.Paid hc v d j) :
    Nonempty (L.Relay U j η) := by
  obtain ⟨l,h⟩ := k.leak
  exact ⟨⟨W,g,hc,M,roof _,pay _,k.rent,k.sensor,l,fun _ => h⟩⟩

end Generic

variable {B : Backdrop} {O : I → Outpost B} {a w : I → B.N}
  {P : Job O a} {Q : Job O w} {h : ∀ i, Hinge (a i) (w i)}
  {K : Thread O w}

lemma keep (coat : Coat U P Q h) (p : ∀ i, Transverse.Strong (O i).sys.mass)
    (hj : 0 < j) (big : Q.Strong U j K) (sm : Q.Small U j K η)
    (cap : Q.Captures U j K η) :
    Keep U P Q j η := by
  obtain ⟨_,s⟩ := coin h p
  have t := turn coat s
  exact ⟨t.silver hj big sm cap,t.forecast,⟨_,sm,cap⟩,⟨_,t.net hj⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Batch
