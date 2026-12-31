module

public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip
public import OAI.NumberTheory.Langlands.WidenUltra
public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Widen.Book
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Lenient
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# The widening square along an echo (sample)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Anchored

open _root_.CategoryTheory DG Graph Widen Lab Catalog Filter Topology

variable {I ι : Type} {U : UFrame I} {L : Lab ι} {G : Graph} {H : I → Graph}
    {S T : Bedplate L G} {m : Seal.Mode} {r : ℝ} {θ : S.C ⟶ T.C}
    {A B : I → Venue L}
    {x : ∀ i, (H i).Rep (A i).C.Obj} {y : ∀ i, (H i).Rep (B i).C.Obj}
    {f : ∀ i, (A i).C ⟶ (B i).C}
    {dx dy da db : ℕ} {s : I → ℝ} {e : ∀ i, G.Dap (H i)}
    {n : S.C ⟶ (family U A).book.C} {w : T.C ⟶ (family U B).book.C}

lemma echo [Price.InitialAPI] [BookLaw]
    (a : S.Anchored m) (h : S.Widening T r θ)
    (bs : S.venue.P.Bench dx) (bt : T.venue.P.Bench dy)
    (ha : (family U A).Stock da) (hb : (family U B).Stock db)
    (d : Dap.Total U.f e)
    (X : (family U A).Echoes S.venue S.gen (fun i => (e i).fill (x i)) n)
    (Y : (family U B).Echoes T.venue T.gen (fun i => (e i).fill (y i)) w)
    (p : ∀ᶠ i in U.f, (A i).Passport (B i) (.id _) (s i) (f i))
    (k : ∀ᶠ i in U.f, Hem (y i) ((x i).post (f i).h))
    (t : Tendsto s U.f (𝓝 r)) :
    θ ≫ w = n ≫ (family U A).bup.send (family U B).bup id f := by
  obtain ⟨v, q⟩ := send_id ha hb p t (h.shows L.base_mem).pos
  apply a.pass_square h bs bt hb.inPrint.bench
    (fun _ hz => m.complete (hb.inPrint.complete hz)) _ Y.toPassport
  · simpa using X.toPassport.comp q
  · have i := (v.issues X.issues).change hb.lenient
      (d.fill_post x fun i => (f i).h)
    refine Banded.trans ?_ (.iso (S.gen.postIso (DMap.hComp _ _)).symm)
    apply Hem.banded
    apply Y.issues.hem i hb.lenient.valid hb.lenient.thin
    filter_upwards [k] with i hi
    exact hi.fill _
  · exact Chart.admits _ (Route.enters_id L)

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Anchored
