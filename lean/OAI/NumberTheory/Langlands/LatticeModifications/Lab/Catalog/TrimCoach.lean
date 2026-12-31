module

public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Bill
import OAI.NumberTheory.Langlands.BUP.Via
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-!
# Trimming an echo to a large set of rows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog

open _root_.CategoryTheory DG Venue Filter

variable {I ι : Type} {U : UFrame I} {L : Lab ι} {A : Venue L} {V : I → Venue L}
  {G : Graph} {X : G.Rep A.C.Obj} {Y : ∀ i, G.Rep (V i).C.Obj}
  {f : A.C ⟶ (mix U V).C}
  {x : ∀ i, (V i).C.Obj → ℂ}

variable [BookLaw] [Price.InitialAPI] {d : ℕ}

omit [BookLaw] [Price.InitialAPI] in
private lemma refresh {P : I → Prop} (h : ∀ᶠ i in U.f, P i) :
    ∃ r : U.Reindex U, ∀ i, P (r i) := by
  classical
  obtain ⟨i,t⟩ := h.exists
  let f j := if P j then j else i
  exact ⟨⟨f, tendsto_id.congr' (h.mono fun j w => (ite_eq_left w).symm)⟩, fun j =>
    show P (if P j then j else i) by split <;> assumption⟩

theorem Echoes.trim {P : I → Prop} (e : (family U V).Echoes A X Y f)
    (s : (family U V).Stock d) (m : Purse U V L.base x)
    (p : ∀ᶠ i in U.f, P i) :
    ∃ r : U.Reindex U, (∀ i, P (r i)) ∧ (family U (V ∘ r)).Stock d ∧
      Purse U (V ∘ r) L.base (fun i => x (r i)) ∧
      ∃ g, (family U (V ∘ r)).Echoes A X (fun i => Y (r i)) g ∧
        bill U V f x = bill U (V ∘ r) g (fun i => x (r i)) := by
  obtain ⟨r,t⟩ := refresh p
  let W := V ∘ r
  let w i := x (r i)
  have n : Purse U W L.base w :=
    ⟨r.tendsto.eventually m.eventually, m.bound.imp fun _ => r.tendsto.eventually⟩
  let B := family U V
  let C := family U W
  let h := B.bup.send C.bup r (fun _ => 𝟙 _)
  have u : C.Stock d := s.reindex r
  have v : B.bup.Via C.bup r (fun _ => 𝟙 _) h :=
    (B.send_reindex r L.base).via s.inPrint u.inPrint
      (L.tube_subset_ctube L.base_mem) L.base_mem (B.band_reindex r)
  refine ⟨r,t,u,n,f ≫ h, ⟨?_,?_⟩,?_⟩
  · have k : (mix U V).Passport (mix U W) (.id _) 1 h :=
      ⟨e.safe, fun hz => (B.send_reindex r _).quotes s.inPrint u.inPrint hz hz v⟩
    have j := e.toPassport.comp k
    rw [mul_one] at j
    exact j
  · exact (v.issues e.issues).iso
      (fun i => ⟨(Y (r i)).postIso (DMap.hId _)⟩)
      ⟨X.postIso (DMap.hComp _ _).symm⟩
  · unfold bill
    have eqn : h.pull (pool U W w) = pool U V x := by
      rw [← DMap.collect_one]
      refine v.collect s.inPrint.valid u.inPrint.valid
        (m.cash.summable s.inPrint) (n.cash.summable u.inPrint)
        r.tendsto one_ne_zero tendsto_const_nhds ?_
      filter_upwards [n.eventually] with i k
      erw [one_smul]
      exact k.pull_id
    rw [← eqn]
    exact (n.cash.take_isCharge u.inPrint).pull_comp f h |>.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
