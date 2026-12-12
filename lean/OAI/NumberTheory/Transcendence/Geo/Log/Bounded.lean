module

public import OAI.NumberTheory.Transcendence.Geo.Log.WedgeSh
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc

/-! # Boundedness and finite generation of forms on a compact space -/

public section

namespace OAI.NumberTheory.Transcendence

open Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh (TopSite X)} {P : PrelogSh R}
variable {M : ModSh R} {x : X}
variable {D : DiffSh P}

namespace ModSh

variable {ι : Type*}

lemma GenAt.exterior (h : M.GenAt x ι) (n : ℕ) :
    (M.exterior n).GenAt x (Set.powersetCard ι n) := by
  obtain ⟨g, hg, hs⟩ := genAt_iff.mp h
  have fr : (R.free ι).FreeAt x ι := ⟨_, univ_mem, R.freeOn_free _ _⟩
  exact (fr.exterior n).genAt.of_surjective (hg.exterior n)
    (hs.mono fun _ => Wedge.map_surjective)

lemma GenAt.stalk_subsingleton [IsEmpty ι] (h : M.GenAt x ι) : Subsingleton (M x) := by
  obtain ⟨g, -, hs⟩ := genAt_iff.mp h
  exact hs.self_of_nhds.subsingleton

lemma FTAt.exterior (h : M.FTAt x) (n : ℕ) : (M.exterior n).FTAt x :=
  let ⟨_, _, gen⟩ := h
  (gen.exterior n).ftAt

lemma FT.exterior (h : M.FT) (n : ℕ) : (M.exterior n).FT :=
  fun x => (h x).exterior n

lemma GenAt.piece (h : D.omega.GenAt x ι) (n : ℕ) :
    (D.piece n).GenAt x (Set.powersetCard ι n) :=
  (h.exterior n).of_surjective ((D.exteriorPiece n).toHom.homRegAt x)
    (.of_forall fun _ => (D.exteriorPiece n _).surjective)

lemma FTAt.piece (h : D.omega.FTAt x) (i : ℤ) : (D.piece i).FTAt x := by
  cases i with
  | ofNat n => obtain ⟨_, _, g⟩ := h; exact (g.piece n).ftAt
  | negSucc n => exact (vbAt_of_subsingleton
      (.of_forall fun y => (D.stalk y).piece_subsingleton_neg (Int.negSucc_lt_zero n))).ftAt

lemma FT.piece (h : D.omega.FT) (i : ℤ) : (D.piece i).FT :=
  fun x => (h x).piece i

lemma GenAt.isLE [Finite ι] (h : D.omega.GenAt x ι) :
    (D.cdga.cx.stalk x).IsLE (Nat.card ι) := by
  intro i hi
  lift i to ℕ using by omega
  have : IsEmpty (Set.powersetCard ι i) :=
    Finite.card_eq_zero_iff.mp (by rw [Set.powersetCard.card]; exact Nat.choose_eq_zero_of_lt (by omega))
  exact (h.piece i).stalk_subsingleton

end ModSh

lemma DiffSh.exists_bound {U : Set X} (hc : IsCompact U) (h : ∀ x ∈ U, D.omega.FTAt x) :
    ∃ n, ∀ x ∈ U, (D.cdga.cx.stalk x).IsLE n := by
  refine hc.induction_on (p := fun S => ∃ n, ∀ x ∈ S, (D.cdga.cx.stalk x).IsLE n)
    ⟨0, fun _ hx => hx.elim⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨n, hn⟩
    exact ⟨n, fun x hx => hn x (h hx)⟩
  · rintro _ _ ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, fun x hx i hi => hx.elim (fun h => hn x h i (by omega))
      (fun h => hm x h i (by omega))⟩
  · intro x hx
    obtain ⟨ι, _, gen⟩ := h x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds gen.eventually, Nat.card ι,
      fun _ hy => ModSh.GenAt.isLE hy⟩

lemma DiffSh.bounded [CompactSpace X] (h : D.omega.FT) : D.cdga.cx.Bounded := by
  obtain ⟨n, hn⟩ := DiffSh.exists_bound isCompact_univ (fun x _ => h x)
  exact ⟨⟨0, fun x _ hi => (D.stalk x).piece_subsingleton_neg hi⟩,
    ⟨n, fun x => hn x trivial⟩⟩

end OAI.NumberTheory.Transcendence
