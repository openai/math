module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Matinee.Retrospect
public import OAI.NumberTheory.Langlands.LatticeModifications.Multiplex
import OAI.NumberTheory.Langlands.BenchFare

/-! # Earning at the finale through genuine takes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open CategoryTheory.Langlands Langlands

open Supply _root_.Filter Lander Emission Langlands.LatticeModifications.Lab _root_.CategoryTheory Langlands.DG
open Wall Wall.Ordnance
open scoped Langlands.Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I Kyr : Type} {U : UFrame I} {V : UFrame Kyr}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}

variable [Serre.Available.{0}]
    (r : Spool x U V)

open _root_.Topology

abbrev showing (p₀ : a.Photo) (c : Seal.Mode) :=
  (r.bill p₀ c).play S.clock.totalDim

structure Playbill (p₀ : a.Photo) (c : Seal.Mode) : Prop where
  ready : (r.hall p₀.g a).Ready
  bench : (r.finale p₀.g a c).P.Bench S.clock.totalDim
  pays : (r.bill p₀ c).Pays (tariff S.clock.totalDim)
  take (X : (r.finale p₀.g a c).C.Obj) : ∃ y, Take X y
  fare {X : (r.finale p₀.g a c).C.Obj} {y} :
    Take X y → ∀ {z}, z ∈ p₀.g.cone.ctube →
      Tendsto (fun j => (r.pass p₀.g a c j).P.fare z (y.1 j)) V.f
        (𝓝 ((r.finale p₀.g a c).P.fare z X))
  retrospective {X : (r.finale p₀.g a c).C.Obj} {y} :
    Take X y →
      Matinee.Retrospect V.f (fun j => (r.shot p₀ j).matinee c (y.1 j)) (r.showing p₀ c X)

variable {r}

lemma Playbill.valid {c} (v : r.Playbill p₀ c) (X) : (r.showing p₀ c X).Valid :=
  (v.retrospective (v.take X).choose_spec).valid

variable [LocalCore C] [SemTensor C] [TailTensor C]

structure OnStage (r : Spool x U V) (border : Legend.Patch l) : Prop extends r.Turning border where
  movies (j) : (r.frame j).Multiplex border

lemma onStage_schedule [U.CI] {H : Fleet R p}
    (h : x.Producer H border) (v : Kyr → Hours U) (c : V.CI)
    (hw : Tendsto (fun j => (v j).W) V.f atTop) :
    (schedule h.toMailbox v V).OnStage border :=
  ⟨turning_schedule h.toMailbox v inferInstance c hw, fun _ => h.multiplex _⟩

variable [PrintLaw] [AlbumLaw] [BookLaw] [Price.InitialAPI] [SealLaw] [TillLaw] [Collapse.RateTheorem]

theorem OnStage.playbill (h : r.OnStage border) (hp : p₀.Admitted border)
    (c : Seal.Mode) : r.Playbill p₀ c := by
  have t := h.toTurning
  have q := t.photo_choir hp
  have l : p₀.g.light r.grade = S.clock.totalDim := by
    rw [Face.light,hp.active.slots,Finset.sum_singleton]
  obtain ⟨a',b'⟩ := AlbumLaw.ready c q.full
  rw [l] at b'
  have p := AlbumLaw.archive c q
  have fare {X : (r.finale p₀.g a c).C.Obj} {y} (g : Take X y) {z} (hz : z ∈ p₀.g.cone.ctube) :
      Tendsto (fun j => (r.pass p₀.g a c j).P.fare z (y.1 j)) V.f
        (𝓝 ((r.finale p₀.g a c).P.fare z X)) := by
    have f := p.inStock.inPrint.fare hz y
    have b := (p.passport.quotes hz).fare X
    rw [one_smul] at b
    rw [Chart.fare_iso _ _ g.some] at f
    erw [b] at f
    exact f.congr fun _ => one_smul ℝ _
  have pays := t.pays hp c
  rw [l] at pays
  refine ⟨a',b',pays,fun X => p.inStock.inPrint.valid.exists_rep _,fun g => fare g,?_⟩
  intro X y g
  refine ⟨fun j => ((h.movies j).cinema (hp.reshoot _) c).matinee_valid _, fun _ => rfl,
    fun hz => (fare g hz).fare_m, ?_, ?_⟩
  · exact fun _ => (pays.trusted X (Venue.staffed b')).scaleGloss _
  · exact fun x _ e l => t.wage hp c x (e.scaleGloss x.healthy.valid l) g

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
