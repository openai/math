module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Layout

/-!
# Poster stands

The stand is defined for arbitrary trial-center strings in each venue.
Use an active layout (available across any legal venue limit) to obtain
the zone laws.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Set Filter _root_.Topology MulOpposite
open FieldSetup MGL Sampling

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {I D X : Type}

variable {y : ℕ → S.QuakeShape} {Z : Finset ℕ} {T : Type*}

open Wall

variable [Fintype I] [DecidableEq I] {Q : Shape (l.roster I)} in
/-- Flat box. -/
def Through {C : Scene Q l.field} (t : ℝ) (x x' : C.Strings) :=
  ∀ i, Tags.String.Box (Tags.depth p _) (fun _ => t) (x i) (x' i)

variable [Fintype I] [DecidableEq I] {Q : Shape (l.roster I)} in
/-- Tier bound. -/
def Holds {C : Scene Q l.field} (n : ℕ) (x : C.Strings) :=
  ∀ i, Tags.String.Bounded (x i) n

namespace Layout

variable [Fintype I] [DecidableEq I]
  (M : Layout l y Z)
  {P : Viewlet l y I} (hw : P.Views Z)
  {Q : Shape (l.roster I)}
  {C : T → Scene Q l.field}
  {v : T → Venue l y}
  (hs : ∀ j, P.Sees (v j) (C j))
  (u : ∀ j, (C j).Strings)
  (a : Poster l I)

def center (j) (h : M.Ready (v j)) :=
  (hs j).pose hw h.complete (u j) (fun i => (a i).base) 1


open Classical in
def stand : Stand v Z where
  atSlot k := {
    reading := M.reading k
    base := M.base k
    mask := (a (hw.index.symm k)).mask
    root j :=
      if h : M.Ready (v j)
      then some (((M.center hw hs u a j h).pair k).loupe _)
      else none
  }

lemma cone_stand : (M.stand hw hs u a).cone = M.cone := rfl

lemma area_stand : (M.stand hw hs u a).area = a.area :=
  Fintype.prod_equiv hw.index.symm _ _ (fun _ => rfl)

lemma mask_stand (i) :
    ((M.stand hw hs u a).atSlot (hw.index i)).mask = (a i).mask :=
  congrArg (fun k => (a k).mask) (hw.index.symm_apply_apply i)

variable {M}

lemma Ready.atSlot {j} (h : M.Ready (v j)) (i) :
    let k := hw.index i
    ∃ X ∈ ((M.stand hw hs u a).atSlot k).root j,
      X.center.string (P.side i) = (hs j).atSlot i (u j) ∧ X.center.label = (a i).base := by
  refine ⟨((M.center hw hs u a j h).pair _).loupe _, ?_, ?_⟩
  · simp [stand,h]
    rfl
  · have e := (hs j).pose_site hw h.complete (u j) (fun i => (a i).base) 1 i
    exact ⟨congrArg Scope.Quake.Site.string e, congrArg Scope.Quake.Site.label e⟩


lemma through_iff {v : Venue l y} {C : Scene Q l.field} (hs : P.Sees v C)
    {x x' : C.Strings} {t} :
    Through t x x' ↔ ∀ i, Tags.String.Synch t (hs.atSlot i x) (hs.atSlot i x') := by
  cases hs
  exact forall_congr' (fun _ => Tags.String.link_iff.symm)

lemma holds_iff {v : Venue l y} {C : Scene Q l.field} (hs : P.Sees v C)
    {x : C.Strings} {n} :
    Holds n x ↔ ∀ i, (hs.atSlot i x).Bounded n := by
  cases hs; exact .rfl

lemma Ready.anchor {j} (h : M.Ready (v j)) {n} (hb : Holds n (u j)) (i) :
    let k := hw.index i
    ∃ X ∈ ((M.stand hw hs u a).atSlot k).root j, X.center.label = (a i).base ∧
      ∀ s, (X.center.string s).Bounded n := by
  obtain ⟨X,hX,e,d⟩ := h.atSlot hw hs u a i
  exact ⟨X,hX,d,h.bounded _ X.center (s := P.side i) (e.symm ▸ (holds_iff (hs j)).mp hb i)⟩

private lemma addr_eq {q : l.Quake} {w} (X : q.Loupe w)
    {d} (hx : X.center.label = d) :
    X.addr = l.geometry.shift d := by
  cases hx; rfl


lemma Ready.to_zone {j} (h : M.Ready (v j))
    {t : ℝ} (ht : 0 < t) (x : (v j).Pose Z)
    (hd : Through (t + M.gap) (u j) ((hs j).strings hw.mem x))
    (hl : a.Trace (hw.label x)) :
    x ∈ (M.stand hw hs u a).zone j (fun _ => t) := by
  intro k _
  obtain ⟨i,rfl⟩ := hw.index.surjective k
  obtain ⟨X,hX,e,d⟩ := h.atSlot hw hs u a i
  rw [Plinth.mem_zone _ hX, mask_stand, addr_eq X d]
  refine ⟨h.pull _ X ht (P.side i) ?_, hl i⟩
  have hy := (through_iff (hs j)).mp hd i
  rwa [← e, Viewlet.Sees.atSlot_strings] at hy

variable {hw hs u a}

lemma Ready.of_zone {j} (h : M.Ready (v j))
    {t : ℝ} (ht : 0 < t) {x : (v j).Pose Z}
    (hx : x ∈ (M.stand hw hs u a).zone j (fun _ => t)) :
    Through t (u j) ((hs j).strings hw.mem x) ∧ a.Trace (hw.label x) := by
  rw [through_iff (hs j), Poster.Trace, ← forall_and]
  intro i
  obtain ⟨X,hX,e,d⟩ := h.atSlot hw hs u a i
  have hy := hx (hw.index i) (hw.mem i)
  rw [Plinth.mem_zone _ hX, mask_stand, addr_eq X d] at hy
  rw [← e, Viewlet.Sees.atSlot_strings]
  exact ⟨h.push _ X ht hy.1 _, hy.2⟩

variable {L : Landing l I D} {b : Packet D (Poster l I)}

lemma Ready.bill_of_zone {j} (h : M.Ready (v j))
    (hb : L.Prime b) {t : ℝ} (ht : 0 < t) {x : (v j).Pose Z}
    (hx : x ∈ (M.stand hw hs u b.foot).zone j (fun _ => t)) :
    Through t (u j) ((hs j).strings hw.mem x) ∧ ∃ d ∈ b.sel, L.label d = hw.label x :=
  (h.of_zone ht hx).imp_right (hb _)

lemma Ready.bill_to_zone (hw : P.Views Z)
    (hs : ∀ j, P.Sees (v j) (C j)) (u : ∀ j, (C j).Strings)
    {j} (h : M.Ready (v j)) (hb : L.Honest b)
    {t : ℝ} (ht : 0 < t) (x : (v j).Pose Z)
    (hd : Through (t + M.gap) (u j) ((hs j).strings hw.mem x))
    {d} (hsel : d ∈ b.sel) (hl : L.label d = hw.label x) :
    ∃ z : (v j).Pose Z, z ∈ (M.stand hw hs u b.foot).zone j (fun _ => t) ∧
      z.offset = x.offset ∧ ∀ k, (z.pair k).string = (x.pair k).string ∧
        l.geometry.Blur (x.label k) (z.label k) := by
  obtain ⟨c,hc,hc'⟩ := hb.locates d hsel
  rw [hl] at hc'
  let z : (v j).Pose Z := ⟨fun k => {x.pair k with label := c (hw.index.symm k)}, x.offset⟩
  have e (i : I) : hw.label z i = c i := congrArg c (hw.index.symm_apply_apply i)
  have ez : (hs j).strings hw.mem z = (hs j).strings hw.mem x := by
    refine (hs j).ext_strings fun i => ?_
    rw [Viewlet.Sees.atSlot_strings, Viewlet.Sees.atSlot_strings]
  refine ⟨z,h.to_zone hw hs u b.foot ht z (ez.symm ▸ hd) ((funext e).symm ▸ hc), rfl, ?_⟩
  intro k
  obtain ⟨i,rfl⟩ := hw.index.surjective k
  exact ⟨rfl, show l.geometry.Blur (hw.label x i) (hw.label z i) from (e i).symm ▸ hc' i⟩

variable {U : UFrame T} {cost : ℕ → ℝ} (hw hs u a)

lemma Ready.root_synch {j} (h : M.Ready (v j)) :
    ∃ z, (hs j).strings hw.mem z = u j ∧
      ∀ t : ℝ, 0 < t → ∀ x ∈ (M.stand hw hs u a).zone j (fun _ => t),
        ∀ k s, Tags.String.Synch t ((z.pair k).string s) ((x.pair k).string s) := by
  let z := M.center hw hs u a j h
  refine ⟨z,(hs j).strings_pose ..,fun t ht x hx k s => ?_⟩
  have hk : (z.pair k).loupe _ ∈ ((M.stand hw hs u a).atSlot k).root j := by
    simp [stand,z,h]; rfl
  exact h.push k ((z.pair k).loupe _) ht ((Plinth.mem_zone _ hk).mp (hx k k.2)).1 s

lemma Active.faint {n} (h : M.Active cost U v)
    {Ω : Z → AutoSpace S.n F → Set (Offset S.n F)}
    (hb : ∀ᶠ j in U.f, Holds n (u j))
    (ha : a.Thin (Ω ∘ hw.index)) (k : Z) :
    let d := (M.stand hw hs u a).atSlot k
    ∃ c, ↑d.mask ⊆ Ω k c ∧ ∀ᶠ j in U.f,
      ∃ X ∈ d.root j, X.center.label = c ∧ ∀ s, (X.center.string s).Bounded n := by
  obtain ⟨i,rfl⟩ := hw.index.surjective k
  refine ⟨(a i).base,?_,?_⟩
  · rw [mask_stand]; exact ha i
  · filter_upwards [h.ready,hb] with j hj hb using hj.anchor hw hs u a hb i

lemma Active.good {n} (h : M.Active cost U v)
    (hb : ∀ᶠ j in U.f, Holds n (u j)) :
    (M.stand hw hs u a).Good U cost := by
  intro k
  obtain ⟨i,rfl⟩ := hw.index.surjective k
  obtain ⟨m,hm⟩ := S.levels.exists_mem (a i).base
  refine ⟨h.base _, max n m, ?_⟩
  filter_upwards [h.ready,hb] with j hj hb
  obtain ⟨X,hX,e,hb'⟩ := hj.anchor hw hs u a hb i
  exact ⟨X,hX,e.symm ▸ S.levels.subset (le_max_right ..) hm, fun s =>
    (hb' s).weaken (by exact_mod_cast le_max_left n m)⟩

lemma Active.staffed {r : Station T l y} {A}
    (hs : ∀ j, P.Sees (r.v j) (C j))
    (h : M.Active cost U r.v) (hv : r.Valid U A) (hz : A.slots = Z) :
    (M.stand hw hs u a).Staffed r A U := by
  refine ⟨hz, fun k => ?_⟩
  obtain ⟨f,hf⟩ := hv.flight.fastest (show k.1 ∈ A.slots from hz.symm ▸ k.2)
  exact ⟨f,hf,h.accepts _ _⟩

lemma reindex_stand {R : Type*} (g : R → T) :
    (M.stand hw hs u a).reindex g =
      M.stand (v := v ∘ g) (C := C ∘ g) hw (fun j => hs (g j)) (fun j => u (g j)) a := rfl

end Layout
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
