module

public import OAI.NumberTheory.Langlands.LatticeModifications.Prism

/-!
# Enlarging at fixed normalized zoom

Give the extras distinct exponents higher than all current ones.
Thus on the fastest microscope they are paid as passive chips.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Supply Terrain Finset

variable {I : Type}

structure Rocket (U : UFrame I) (z : I → Badge → ℕ) (a : Badge) (A : Badges) : Prop where
  fast : Fastest U z A a
  even (i b) : b ∉ A → z i b = z i a
  mild : ∀ b ∈ A, b.exp < 1
  flight : Flight U A Badge.chip (fun i => (lens (z i)).micro)

namespace Rocket

variable {U : UFrame I} {z : I → Badge → ℕ} {a : Badge} {A : Badges}

lemma raise (r : Rocket U z a A) (b : Badge)
    (big : ∀ d ∈ A, d.exp < b.exp) (hb : b.exp < 1) :
    Rocket U z a (insert b A) := by
  let m d i := (lens (z i)).micro d
  have fresh : b ∉ A := fun h => lt_irrefl _ (big b h)
  have e : m b = m a := funext fun i => congrArg zoomMicro (r.even i b fresh)
  have lower d (h : d ∈ A) : d.chip.expo < b.chip.expo := Rat.cast_lt.mpr (big d h)
  have h : FasterChip U a.chip (m a) b.chip (m b) :=
    .inl ⟨e.symm,lower _ r.fast.1⟩
  have cmp d (hd : d ∈ A) :
      FasterChip U d.chip (m d) b.chip (m b) ∨ FasterChip U b.chip (m b) d.chip (m d) := by
    by_cases ed : d = a
    · exact .inl (ed ▸ h)
    rcases r.fast.2 _ hd ed with ⟨w,_⟩|g
    · exact .inl (.inl ⟨(e.trans w).symm,lower d hd⟩)
    · exact .inr (.inr (e.symm ▸ g))
  have big' : ∀ c ∈ insert b A, BigMicro U (fun i => (lens (z i)).micro c) := by
    have : BigMicro U (m b) := e.symm ▸ r.flight.big a r.fast.1
    exact (forall_mem_insert ..).mpr ⟨this,r.flight.big⟩
  refine ⟨⟨mem_insert_of_mem r.fast.1,?_⟩,
    fun _ _ f => r.even _ _ (fun h => f (mem_insert_of_mem h)),
    (forall_mem_insert ..).mpr ⟨hb,r.mild⟩,
    ⟨big',?_,.canonical big' (fun _ _ => rfl)⟩⟩
  · exact (forall_mem_insert ..).mpr ⟨fun _ => h,r.fast.2⟩
  · intro c hc d hd eq n
    rcases mem_insert.mp hc with rfl|hc' <;> rcases mem_insert.mp hd with rfl|hd
    · cases n rfl
    · exact (cmp d hd).symm
    · exact cmp c hc'
    · exact r.flight.compare _ hc' _ hd eq n

lemma grow (r : Rocket U z a A) (c : Col) {q : ℚ} (hq : 0 < q) :
    ∃ b : Badge, b ∉ A ∧ Rocket U z a (insert b A) ∧ b.col = c ∧ b.q = q := by
  have ha : A.Nonempty := ⟨_,r.fast.1⟩
  obtain ⟨t,lo,hi⟩ := exists_between (sup'_lt_iff ha |>.mpr r.mild)
  have lo := (sup'_lt_iff ha).mp lo
  let b : Badge := ⟨0,0,c,q,hq,t,a.lower.trans (lo _ r.fast.1).le,hi.le⟩
  exact ⟨b, fun hb => lt_irrefl _ (lo b hb), r.raise _ lo hi,rfl,rfl⟩

end Rocket

structure Armory (P : Badges) (f : Face) (q : Col → ℚ) : Prop where
  face : P.face = f
  inj : Set.InjOn Badge.col ↑P
  rate : ∀ b ∈ P, b.q = q b.col

variable {P : Badges} {f : Face} {q : Col → ℚ}

lemma Armory.width (w : Armory P f q) {c} (hc : c ∈ f) : P.width c = q c := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (w.face.symm ▸ hc)
  unfold Badges.width
  rw [sum_eq_single_of_mem b hb]
  · simpa [Badge.width] using w.rate b hb
  · intro d hd n
    exact ite_eq_right (fun e => n (w.inj hd hb e))

def Armory.badge (w : Armory P f q) : P ≃ f :=
  Equiv.ofBijective
    (fun b => ⟨b.val.col,w.face ▸ mem_image_of_mem _ b.prop⟩) <| by
      constructor
      · intro x y e
        exact Subtype.ext (w.inj x.prop y.prop (congrArg Subtype.val e))
      · intro c
        obtain ⟨b,hb,e⟩ := mem_image.mp (show c.val ∈ P.face from w.face.symm ▸ c.prop)
        exact ⟨⟨b,hb⟩,Subtype.ext e⟩

lemma Armory.expand (w : Armory P f q) {b : Badge} (fresh : b.col ∉ f)
    (h : b.q = q b.col) : Armory (insert b P) (insert b.col f) q where
  face := by rw [←w.face]; exact image_insert ..
  rate := (forall_mem_insert ..).mpr ⟨h,w.rate⟩
  inj := by
    intro x hx y hy e
    have n z (hz : z ∈ P) : z.col ≠ b.col := fun p =>
      fresh (w.face ▸ mem_image.mpr ⟨_,hz,p⟩)
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · rfl
    · cases n y hy' e.symm
    · cases n x hx' e
    · exact w.inj hx' hy' e

variable {U : UFrame I} {z : I → Badge → ℕ} {a : Badge} {A : Badges}

lemma Rocket.stack (r : Rocket U z a A) (pos : ∀ c ∈ f, 0 < q c) :
    ∃ P : Badges, Armory P f q ∧ Disjoint A P ∧ Rocket U z a (A ∪ P) := by
  induction f using Finset.induction with
  | empty =>
    use ∅
    simpa using (show Armory ∅ ∅ q ∧ Rocket U z a A from
      ⟨⟨by rfl,by simp,by simp⟩,r⟩)
  | @insert c f fresh ih =>
    obtain ⟨P,w,d,r'⟩ := ih (fun _ h => pos _ (mem_insert_of_mem h))
    obtain ⟨b,n,res,rfl,hb⟩ := r'.grow c (pos c (mem_insert_self ..))
    refine ⟨_,w.expand fresh hb, disjoint_insert_right.mpr ⟨?_,d⟩, ?_⟩
    · exact fun h => n (mem_union_left _ h)
    · rwa [union_insert]

end OAI.NumberTheory.Langlands.LatticeModifications.Point
