module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Ember
public import OAI.NumberTheory.Langlands.DG.Stem.Perform
public import OAI.NumberTheory.Langlands.DG.Stem.Bay.Ride.RideSmoke

/-!
# Annual shots as rides
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

abbrev Keys (U : UFrame I) (A B : I → Heart) :=
  studio U.f (harbor U A).C (harbor U B).C

def key (U : UFrame I) (e : Test A B) : (Keys U A B).Obj :=
  fun i => op (e i)

-- Speed defeq through nested categories.
set_option backward.isDefEq.lazyProjDelta false in
def keyMap (U : UFrame I) {e d : Test A B} (g : ∀ i, AT (e i) (d i)) :
    key U e ⟶ key U d :=
  pack _ _ (fun i => opMap (g i))

variable (U) (s : Family A B)

def duet : (arrow ⤇ Keys U A B).Obj :=
  arrow.mk (keyMap U (e := src s) (d := dst s) (fun i => (s i).g))

-- Speed defeq through nested categories.
set_option backward.isDefEq.lazyProjDelta false in
lemma duet_year : ∀ᶠ i in U.f, year (duet U s).arr i = opMap (s i).g := by
  unfold duet; rw [arrow.mk_arr]
  exact year_pack _ _ _

variable {U} [RoofLaw]

lemma perform_follows {K : Shape} (w : (K ⤇ Keys U A B).Obj) (k : K.Obj)
    {e : Test A B} (h : w.ob k = key U e) :
    Follows e (fun X => ((perform w).ob X).ob k) := by
  intro X
  filter_upwards [check_iso w k X] with i a
  change Nonempty (_ ≅ (key U e i).ob (X i))
  rw [← h]
  exact ⟨asIso (check w k X i)⟩

def song (U : UFrame I) (s : Family A B) :
    (yard U A ⇉ (arrow ⤇ yard U B)).Obj :=
  perform (duet U s)

lemma song_src : Follows (src s) (fun X => ((song U s).ob X).ob false) :=
  perform_follows (duet U s) false rfl

lemma song_dst : Follows (dst s) (fun X => ((song U s).ob X).ob true) :=
  perform_follows (duet U s) true rfl

lemma song_smoke (X) :
    ∀ᶠ i in U.f, (price _).cost (year ((song U s).ob X).arr i) = flare (s i) (X i) := by
  filter_upwards [perform_arm (duet U s) arrow.arrow_gen X, duet_year U s,
    check_iso (duet U s) false X, check_iso (duet U s) true X]
    with i h e a b
  change _ = _ ≫ atV (year (duet U s).arr i) _ at h
  rw [e] at h
  exact @cost_square _ (price (B i).C) _ _ _ _ _ _ _ _ a b h

variable [BUP.Law] [U.CI]

lemma canon [RangeLaw.{0}] {M} (a : Paid U (src s)) (b : Budget U (dst s) M) :
    ∃ r : (harbor U A).Ride (harbor U B) arrow,
      (∀ V, (harbor U B).price.mass ((r.low.ob V).ob true) ≤ M * (harbor U A).price.mass V) ∧
      ∀ {X V}, (harbor U A).Tickets X V →
        Tendsto (fun i => flare (s i) (X i)) U.f
          (𝓝 ((harbor U B).price.cost (r.low.ob V).arr)) := by
  have p : ∀ k, (harbor U A).Pays (harbor U B) (fun X => ((song U s).ob X).ob k) := by
    rintro (_|_)
    · exact (song_src s).pays a
    · exact (song_dst s).pays ⟨_,b⟩
  obtain ⟨r,e⟩ := Bay.ride _ p
  refine ⟨r, (song_dst s).cost ?_ b, fun {X V} t => (r.smoke t).congr' ?_⟩
  · rw [← e]
    exact r.points true
  · rw [e]
    exact song_smoke s X

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
