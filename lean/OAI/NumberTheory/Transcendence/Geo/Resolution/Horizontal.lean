module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Journey
import OAI.NumberTheory.Transcendence.Geo.Resolution.Spread
import OAI.NumberTheory.Transcendence.Geo.Ideal.Map

/-!
# Adding horizontal labels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

variable {ι : Type} {D : ι → U.IdealSheafData} {S : Set ι} {e : ι → ℕ} {b : ι}
  {T : Journey f V g X} {I : X.X.IdealSheafData}

namespace Journey

structure Labels (T : Journey f V g X) (D : ι → U.IdealSheafData)
    (S : Set ι) (e : ι → ℕ) : Prop where
  inj : S.InjOn e
  lt : ∀ i ∈ S, e i < X.n
  label : ∀ i ∈ S, (X.wall (e i)).comap T.j = D i
  complete : T.Complete (e '' S)

lemma Labels.follows (h : T.Labels D S e)
    {s : Step X Y} {T' : Journey f V g Y} (q : T.Follows s T') :
    T'.Labels D S e where
  inj := h.inj
  lt i hi := by rw [s.next]; exact Nat.lt_succ_of_lt (h.lt i hi)
  label i hi := (q.wall _).trans (h.label i hi)
  complete := q.complete h.complete (by rintro ⟨i,hi,eq⟩; exact (h.lt i hi).ne eq)

-- Next horizontal is already good on the interior.

lemma Labels.meets (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b) (u : U) :
    Meets (X.border (T.j u)) ∅ (I.stalk (T.j u)) 1 := by
  refine meets_iff.mpr fun L hL _ => ?_
  have free := (h.complete _).mpr (Set.mem_range_self u)
  have ex (l : L) : l.val ∈ e '' S :=
    by_contra fun hn =>
      ((X.border _).mem_active.mp (hL l.property)) (free _ hn)
  choose a ha ea using ex
  let r : Option L → ι
    | none => b
    | some l => a l
  have inj : Function.Injective r := by
    have ne (l) : b ≠ a l := fun h => hb (h.symm ▸ ha l)
    rintro (_|l) (_|m) he
    · rfl
    · exact (ne m he).elim
    · exact (ne l he.symm).elim
    · exact congrArg some (Subtype.ext ((ea l).symm.trans ((congrArg e he).trans (ea m))))
  have := snc.smooth
  have hc := clean_snc (hx := (g ≫ f).smoothAt u) snc inj
  rw [iSup_option, show Nat.card (Option L) = 1 + L.card from by
    simp [Nat.card_eq_fintype_card, add_comm]] at hc
  change CleanAt (X.π.smoothAt (T.j u))
    (I.stalk (T.j u) ⊔ L.sup (fun l => (X.wall l).stalk (T.j u))) _
  apply clean_of_open T.base (hy := (g ≫ f).smoothAt u)
  rw [Ideal.map_sup, ← stalk_comap, eq, Finset.sup_eq_iSup, iSup_subtype', Ideal.map_iSup]
  have he (l : L) :
      ((X.wall l).stalk (T.j u)).map (T.j.mapOs u) = (D (a l)).stalk u := by
    rw [← ea l, ← stalk_comap, h.label _ (ha l)]
  rw [iSup_congr he]
  exact hc

lemma Labels.good (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b) (u : U) :
    X.Good True I (T.j u) := by
  have m := h.meets snc hb eq u
  obtain ⟨t,ht⟩ := m.clean.exists_generator
  exact .inr ⟨trivial,t,van_le.mp ht.le,ht.symm ▸ m⟩

open Filter Topology

private lemma clean_eq {x : X.X} {J K : Ideals X} {c : ℕ}
    (hJ : Spread x J) (hK : Spread x K)
    (le : J x ≤ K x) (ne : K x ≠ ⊤) (hc : Clean (J x) c)
    (fr : ∃ᶠ y in 𝓝 x, K y ≠ ⊤ ∧ Clean (K y) c) :
    J x = K x := by
  refine le_antisymm le (by_contra fun hn => ?_)
  have le' := (((hc.neat.isPrime (proper_of_le le ne)).mul_le).mp
    (Ideal.quotBy_mul_le (J := K x))).resolve_right hn
  obtain ⟨y,⟨ny,cy⟩,ly,jy,ry⟩ := (fr.and_eventually
    ((hJ.eventually_le hK le).and
      ((hJ.clean hc).and ((hJ.quot hK).eventually_le hJ le')))).exists
  rw [jy.eq_of_le cy ly ny] at ry
  refine ny (top_unique (le_trans ?_ ry))
  exact Ideal.le_quotBy_iff.mpr Ideal.mul_le_right

lemma Labels.closure (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b)
    (good : ∀ x, X.Good True I x) :
    X.CanAdd ((D b).map T.j) := by
  let K := (D b).map T.j
  have eq' : K.comap T.j = D b := comap_map ..
  have le : I ≤ K := le_map_iff_comap_le.mpr eq.le
  intro x
  change Meets (X.border x) ∅ (K.stalk x) _
  by_cases nx : K.stalk x = ⊤
  · rw [nx]; exact meets_top
  obtain ⟨-,r,mr,meets⟩ := (good x).resolve_left (proper_of_le (stalk_mono le x) nx)
  obtain ⟨t,ht,rfl⟩ := Spread.extend_term r
  have cl : x ∈ _root_.closure (T.j '' ((D b).support : Set U)) := by
    have hx : x ∈ ((D b).map T.j).support := (mem_support_iff_stalk_ne_top K).mpr nx
    rw [support_map] at hx
    exact hx
  have e : van (t x) = K.stalk x := by
    apply clean_eq (Spread.principal ht) (Spread.stalk K)
      (van_le.mpr (stalk_mono le x mr)) nx meets.clean
    refine (mem_closure_iff_frequently.mp cl).mono ?_
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_,(h.meets snc hb eq' u).clean⟩
    have ne' := (mem_support_iff_stalk_ne_top (D b)).mp hu
    rwa [← eq', stalk_comap, Ne, map_top_iff] at ne'
  rw [← e]
  exact meets

lemma free_add {K : X.X.IdealSheafData} (a : X.CanAdd K)
    (H : Set ℕ) (x : X.X) :
    a.scene.Free (insert X.n H) x ↔ X.Free H x := by
  change (∀ l, l ∉ insert X.n H → (X.more K l).stalk x = ⊤) ↔ _
  simp only [Set.mem_insert_iff, not_or]
  constructor
  · intro h l hl
    by_cases he : l = X.n
    · exact X.past x l he.ge
    have := h l ⟨he,hl⟩
    rwa [Scene.more, ite_eq_right he] at this
  · rintro h l ⟨he,hl⟩
    rw [Scene.more, ite_eq_right he, h l hl]

end Journey

def Horizontal (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B)
    (D : ι → U.IdealSheafData) (S : Set ι) : Prop :=
  ∃ (X : Scene k) (T : Journey f V g X) (e : ι → ℕ), T.Labels D S e

namespace Journey.Labels

lemma add (h : T.Labels D S e) (hb : b ∉ S)
    {K : X.X.IdealSheafData} (a : X.CanAdd K) (eq : K.comap T.j = D b) :
    Horizontal f V g D (insert b S) := by
  classical
  let l := Function.update e b X.n
  have lb : l b = X.n := Function.update_self ..
  have old (i) (hi : i ∈ S) : l i = e i :=
    Function.update_of_ne (fun (he : i = b) => hb (he ▸ hi)) ..
  let R : Journey f V g a.scene := {
    p := T.p, proj := T.proj, over := T.over, j := T.j, op := T.op
    comm := T.comm, interior := T.interior, ample := T.ample }
  refine ⟨_,R,l,?_,?_,?_,?_⟩
  · rw [Set.injOn_insert hb, lb, Set.image_congr old]
    exact ⟨h.inj.congr (fun i hi => (old i hi).symm),
      by rintro ⟨i,hi,eq⟩; exact (h.lt i hi).ne eq⟩
  · rintro i (hi|hi)
    · rw [hi, lb]; exact Nat.lt_succ_self _
    · rw [old i hi]; exact Nat.lt_succ_of_lt (h.lt i hi)
  · intro i hi
    change (X.more K (l i)).comap T.j = D i
    rcases hi with hi|hi
    · rw [hi, lb, Scene.more, ite_eq_left rfl, eq]
    · rw [old i hi, Scene.more, ite_eq_right (h.lt i hi).ne, h.label i hi]
  · rw [Set.image_insert_eq, lb, Set.image_congr old]
    exact fun x => (free_add a _ x).trans (h.complete x)

/-- The gentle principalization of the closure can be run away from the interior.
At the end the label extends as an additional wall. -/
lemma run [IsQuasiProjective f] (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b)
    (r : Run True X I) :
    Horizontal f V g D (insert b S) := by
  induction r with
  | finish good =>
    exact h.add hb (h.closure snc hb eq good) (comap_map ..)
  | step s suit _ ih =>
    obtain ⟨_,q⟩ := T.step s (fun u => suit.avoids _ (h.good snc hb eq u))
    exact ih (h.follows q) ((q.transform _).trans eq)

end Journey.Labels

lemma Vertical.horizontal [IsQuasiProjective f] (v : Vertical f V g)
    (snc : (g ≫ f).SNC D) (S : Set ι) : Horizontal f V g D S := by
  have := snc.finite
  refine Set.Finite.induction_on S S.toFinite ?_ ?_
  · obtain ⟨X,T,hT⟩ := v
    exact ⟨X,T,fun _ => 0, Set.injOn_empty _, by simp, by simp, by rwa [Set.image_empty]⟩
  · rintro b S hb _ ⟨X,T,e,h⟩
    exact h.run snc hb (comap_map ..) (X.run True _)

end OAI.NumberTheory.Transcendence.Resolution
