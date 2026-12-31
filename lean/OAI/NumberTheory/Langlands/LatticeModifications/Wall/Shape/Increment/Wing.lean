module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment
import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw

/-! Restricted actor parameters. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment

open Langlands

open Langlands.AG Profile

variable {R : Roster} {S : Shape R} {l : ℕ}
  {A : Type} [CommRing A] [PerfectRing A R.p] [ZeroCast A R.p]
  {B : Type} [CommRing B] [PerfectRing B R.p] [ZeroCast B R.p]

/-- The full coordinates with zeros on the rungs. -/
def pad (v : S.Wing l → A) : S.Full l → A :=
  fun i => if h : i.1.Divided ∧ i.2.val = 0 then 0 else v ⟨i,h⟩

private lemma regular_p : IsRegular (R.p : WittVector R.p A) := by
  have h : IsRightRegular ((R.p : WittVector R.p A)^1) := by
    intro x y e
    apply WittVector.ext_digit
    intro i
    simpa only [WittVector.digit_mul_pow_add] using
      congrArg (fun z => WittVector.digit z (i+1)) e
  rw [pow_one] at h
  refine ⟨?_,h⟩
  intro x y e
  apply h
  dsimp
  rwa [mul_comm, mul_comm y]

private lemma divides_p (x : WittVector R.p A) (h : x.digit 0 = 0) :
    (R.p : WittVector R.p A) ∣ x := by
  obtain ⟨y,hy⟩ := WittVector.exists_digit (p := R.p) (fun i => x.digit (i+1))
  refine ⟨y,?_⟩
  rw [mul_comm,← pow_one (R.p : WittVector R.p A)]
  apply WittVector.ext_digit
  rintro (_|i)
  · rw [h, WittVector.digit_mul_pow_of_lt y Nat.zero_lt_one]
  rw [WittVector.digit_mul_pow_add,hy]


variable [NeZero l]

private lemma mixed {v : S.Wing l → A} (h : Good (pad v)) (b : S.Block)
    (e : b.Factors) (r c : Fin b.count)
    (hd : Entry.Divided ⟨b,e,r,c⟩)
    (hne : r ≠ c) :
    (R.p : WittVector R.p A) ∣ Gauge.matrix ((roll h).block b) e r c := by
  rw [matrix_block_roll,Pi.add_apply,Pi.one_apply,Matrix.add_apply,
    Matrix.one_apply, ite_eq_right hne,zero_add]
  apply divides_p
  change (raw (pad v) ⟨b,e,r,c⟩).digit 0 = 0
  rw [digit_raw,dite_eq_left (NeZero.pos l),pad]
  exact dite_eq_left ⟨hd,rfl⟩

lemma exists_edge {v : S.Wing l → A} (h : Good (pad v)) (i : R.I) (j) :
    ∃ u : ((S.profile i).step j).Edge (R.p : WittVector R.p A),
      Step.Edge.src u = ((roll h i).before j) := by
  let s := (S.profile i).step j
  let b : S.Block := .inl ⟨i,j⟩
  rw [Step.Edge.exists_src_iff]
  rintro ⟨⟨r,hr⟩,⟨c,hc⟩⟩
  exact mixed h b s.factor r c ⟨hr,hc⟩ (by rintro rfl; contradiction)

def crew {v : S.Wing l → A} (h : Good (pad v)) (i : R.I) :
    (S.profile i).Actors (fun _ => (R.p : WittVector R.p A)) :=
  (fun j => (exists_edge h i j).choose, (roll h i).last)

lemma outgoing_crew {v : S.Wing l → A} (h : Good (pad v)) (i : R.I) :
    Actors.outgoing (crew h i) = roll h i :=
  Prod.ext (funext fun j => (exists_edge h i j).choose_spec) rfl


lemma outgoing_injective {i : R.I} :
    Function.Injective
      (Actors.outgoing (P := S.profile i) (t := fun _ => (R.p : WittVector R.p A))) := by
  intro a b h
  refine Actors.ext (fun j => ?_) (congrArg VertexData.last h)
  exact Step.Edge.src_injective regular_p (congrArg (fun x => x.1 j) h)

omit [PerfectRing A R.p] [ZeroCast A R.p] [PerfectRing B R.p] [ZeroCast B R.p] [NeZero l] in
lemma map_pad (v : S.Wing l → A) (f : A →+* B) :
    f ∘ pad v = pad (f ∘ v) := by
  ext i
  simp [pad,apply_dite f]

omit [ZeroCast A R.p] [ZeroCast B R.p] [NeZero l] in
lemma Good.map_pad {v : S.Wing l → A} (h : Good (pad v)) (f : A →+* B) :
    Good (pad (f ∘ v)) :=
  Increment.map_pad v f ▸ h.map f

omit [ZeroCast A R.p] [NeZero l] in
lemma roll_congr {v w : S.Full l → A}
    (e : v = w) (h : Good v) (k : Good w) :
    roll h = roll k := by cases e; rfl

lemma map_crew (f : A →+* B) {v : S.Wing l → A} (h : Good (pad v)) (i : R.I) :
    Actors.map (WittVector.map f) (fun _ => map_natCast ..) (crew h i) =
      crew (h.map_pad f) i := by
  apply outgoing_injective
  change VertexData.map (WittVector.map f) (Actors.outgoing (crew h i)) = _
  rw [outgoing_crew, outgoing_crew]
  exact congrFun ((map_roll f h).trans (roll_congr (map_pad ..) _ _)) i


variable (k : ℕ) [NeZero k]

/-- Drop the close/frame increments past the indicated precision. -/
def shave (v : S.Wing l → A) : S.Wing l → A
  | ⟨⟨⟨.inr _,_⟩,j⟩,h⟩ => if j.val < k then v ⟨_,h⟩ else 0
  | ⟨⟨⟨.inl _,_⟩,_⟩,h⟩ => v ⟨_,h⟩

omit [PerfectRing A R.p] [ZeroCast A R.p] [PerfectRing B R.p] [ZeroCast B R.p]
    [NeZero l] [NeZero k] in
lemma map_shave (v : S.Wing l → A) (f : A →+* B) :
    f ∘ shave k v = shave k (f ∘ v) := by
  funext ⟨⟨⟨b,g⟩,j⟩,h⟩
  cases b <;> simp [shave,apply_ite f]

omit [PerfectRing A R.p] [ZeroCast A R.p] [NeZero l] in
lemma shave_self (v : S.Wing l → A) : shave l v = v := by
  funext ⟨⟨⟨b,g⟩,j⟩,h⟩
  cases b <;> simp [shave]

set_option backward.isDefEq.respectTransparency.types false in
lemma Good.shave {v : S.Wing l → A} (h : Good (pad v)) :
    Good (pad (Increment.shave k v)) := by
  rw [good_iff] at h ⊢
  intro b e
  have H : low (pad (Increment.shave k v)) b = low (pad v) b := by
    ext
    cases b <;> simp [low, pad, Increment.shave, NeZero.pos k]
  rw [H]
  exact h b e


variable (F : Gauge R.n R.E (WittVector R.p A) →* Gauge R.n R.E (WittVector R.p A))

/-- Matrix in wing chart, at given full center. The initial vertex experiences
the twisted close change, possibly from a reduced close increment depending on
`k`. At `k=l`, genuine actor. -/
def fly (x : S.Matrices (WittVector R.p A)) {v : S.Wing l → A} (h : Good (pad v)) :
    S.Matrices (WittVector R.p A) :=
  (fun i => Actors.incoming F (crew (h.shave k) i))⁻¹ * x * roll h

lemma crew_congr {v w : S.Wing l → A} (e : v = w)
    (h : Good (pad v)) (g : Good (pad w)) : crew h = crew g := by cases e; rfl

lemma fly_act (x : S.Matrices (WittVector R.p A))
    {v : S.Wing l → A} (h : Good (pad v)) (i) :
    fly l F x h i = Actors.act F (crew h i)⁻¹ (x i) := by
  rw [Actors.act,map_inv,map_inv,inv_inv,outgoing_crew, fly,
    crew_congr (shave_self v) _ h]
  rfl

lemma fly_map (f : A →+* B)
    (G : Gauge R.n R.E (WittVector R.p B) →* Gauge R.n R.E (WittVector R.p B))
    (hg : ∀ a, Gauge.map (WittVector.map f) (F a) = G (Gauge.map (WittVector.map f) a))
    (x : S.Matrices (WittVector R.p A))
    {v : S.Wing l → A} (h : Good (pad v)) :
    Matrices.map (WittVector.map f) (fly k F x h) =
      fly k G (Matrices.map (WittVector.map f) x) (h.map_pad f) := by
  rw [fly,fly,map_mul,map_mul,map_inv,map_roll,
    roll_congr (map_pad ..) _ (h.map_pad f)]
  congr 3
  funext i
  change VertexData.map _ (Actors.incoming _ (crew _ i)) = _
  have eq := (map_crew f (h.shave k) i).trans
    (congrFun (crew_congr (map_shave ..) _ ((h.map_pad f).shave k)) i)
  rw [← eq]
  exact VertexData.ext (fun j => Actors.map_prev F _ _ G hg _ _) (Actors.map_left F _ _ G hg _ _)


omit [PerfectRing A R.p] [ZeroCast A R.p] [NeZero l] in
@[simp] lemma pad_zero : pad (0 : S.Wing l → A) = 0 := by
  ext
  simp [pad]

omit [PerfectRing A R.p] [ZeroCast A R.p] [NeZero l] [NeZero k] in
@[simp] lemma shave_zero : shave k (0 : S.Wing l → A) = 0 := by
  funext ⟨⟨⟨b,g⟩,j⟩,h⟩
  cases b <;> simp [shave]

lemma fly_zero (x : S.Matrices (WittVector R.p A))
    (h : Good (pad (0 : S.Wing l → A))) : fly k F x h = x := by
  have hi (i) : crew h i = 1 := by
    apply outgoing_injective
    rw [outgoing_crew,map_one,roll_congr pad_zero _ good_zero,roll_zero]
    rfl
  rw [fly, crew_congr (shave_zero k) _ h, roll_congr pad_zero _ good_zero,roll_zero]
  have eq : (fun i => Actors.incoming F (crew h i)) = (1 : S.Matrices _) := by
    funext i; rw [hi,map_one]; rfl
  rw [eq, inv_one, one_mul,mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment
