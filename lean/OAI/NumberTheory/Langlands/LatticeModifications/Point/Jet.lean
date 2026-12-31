module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Castle
public import OAI.NumberTheory.Langlands.LatticeModifications.Copious

/-!
# Literal and physical profiles in palette extensions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point


open Supply Finset Filter

variable {I : Type} {U : UFrame I} {x : Badge → Chip} {k : I → MicroLens}
  {A : Badges} {a : Badge}


namespace Jet

/-- First width is for book pricing, second physical. -/
abbrev Coin := ℚ × ℝ

def diag : ℚ →+ Coin :=
  (AddMonoidHom.id ℚ).prod (Rat.castHom ℝ).toAddMonoidHom

def gold (p : Coin) := 0 < p.1 ∧ 0 < p.2

lemma gold_diag {q : ℚ} (pos : 0 < q) : gold (diag q) :=
  ⟨pos,Rat.cast_pos.mpr pos⟩

def value (x : Badge → Chip) (b : Badge) : Coin :=
  (b.q, (x b).width)

structure Mint (x : Badge → Chip) where
  G : AddSubgroup Coin
  diag_mem q : diag q ∈ G
  mem b : value x b ∈ G
  issue (c : Col) (t : ℚ) (p : Coin) : t ∈ Set.Ioo (1/100) 1 → p ∈ G → gold p →
    ∃ b : Badge, b.col = c ∧ b.exp = t ∧ value x b = p ∧ (x b).expo = t ∧ (x b).Bronze

def Mint.literal : Mint Badge.chip where
  G := diag.range
  diag_mem _ := ⟨_,rfl⟩
  mem b := ⟨b.q,rfl⟩
  issue c t p ht h g := by
    obtain ⟨q,rfl⟩ := h
    exact ⟨⟨0,0,c,q,g.1,t,ht.1.le,ht.2.le⟩, rfl,rfl,rfl,rfl,rfl⟩

lemma Mint.copious (h : Copious x) : Nonempty (Mint x) := by
  obtain ⟨G,rat,mem,issue⟩ := h
  refine ⟨⟨G.comap (AddMonoidHom.snd ℚ ℝ),rat,mem,?_⟩⟩
  intro c t p ht hp g
  let b : Badge := ⟨0,0,c,p.1,g.1,t,ht.1.le,ht.2.le⟩
  obtain ⟨d,u,v,w,f,e,z⟩ := issue b p.2 hp g.2
  exact ⟨d,u,w,Prod.ext v f,e.trans (congrArg _ w),z⟩

end Jet

/-- Ability to add new badges on the fastest microscope, retaining primacy. -/
structure Jet (U : UFrame I) (x : Badge → Chip) (k : I → MicroLens)
    (a : Badge) (A : Badges) : Prop where
  flight : Flight U A x (fun i => (k i).micro)
  fast : FastestChip U A x (fun b i => (k i).micro b) a
  mild : (x a).expo < 1
  even (i b) : b ∉ A → (k i).micro b = (k i).micro a
  bronze : (x a).Bronze

namespace Jet

lemma insert_badge (j : Jet U x k a A) (b : Badge)
    (above : (x a).expo < (x b).expo)
    (close : ∀ d ∈ A, (x a).expo < (x d).expo → (x b).expo < (x d).expo)
    (bronze : (x b).Bronze) :
    b ∉ A ∧ Jet U x k a (insert b A) := by
  let m d i := (k i).micro d
  have fresh : b ∉ A := fun h => (close b h above).false
  have e : m a = m b := funext fun i => (j.even i b fresh).symm
  obtain ⟨flight,fast⟩ := Flight.pewter (m := m) j.flight j.fast j.bronze bronze e above close
  exact ⟨fresh,flight,fast,j.mild,
    fun i d h => j.even i d (fun z => h (mem_insert_of_mem z)), j.bronze⟩

structure Polished (x : Badge → Chip) (b : Badge) : Prop where
  mild : b.exp < 1
  trueExponent : (x b).expo = b.exp
  bronze : (x b).Bronze

lemma Polished.literal {b : Badge} (b' : Polished x b) {q}
    (v : value x b = diag q) : x b = b.chip :=
  Chip.Bronze.ext b'.bronze b.bronze ((congrArg Prod.snd v).trans
    (congrArg (fun p : Coin => (p.1 : ℝ)) v.symm)) b'.trueExponent

lemma grow (j : Jet U x k a A) (M : Mint x) (c : Col) {p : Coin}
    (hp : p ∈ M.G) (pos : gold p) :
    ∃ b : Badge, b ∉ A ∧ Jet U x k a (insert b A) ∧
      b.col = c ∧ value x b = p ∧ Polished x b := by
  let s := insert (1:ℝ)
    (((A.filter fun d => (x a).expo < (x d).expo).image fun d => (x d).expo) : Finset ℝ)
  have ne : s.Nonempty := ⟨1,mem_insert_self ..⟩
  have hi : (x a).expo < s.min' ne := by
    refine (lt_min'_iff ..).mpr ?_
    exact (forall_mem_insert ..).mpr
      ⟨j.mild,forall_mem_image.mpr (fun d hd => (mem_filter.mp hd).2)⟩
  obtain ⟨t,lo,h⟩ := exists_rat_btwn hi
  have h := (lt_min'_iff ..).mp h
  have ht : t ∈ Set.Ioo (1/100) 1 := by
    have l := (x a).expo_min.trans_lt lo
    have u : (t : ℝ) < 1 := h 1 (mem_insert_self ..)
    constructor
    · apply (Rat.cast_lt (K := ℝ)).mp; push_cast; exact l
    · exact_mod_cast u
  obtain ⟨b,col,exp,v,e,z⟩ := M.issue c t p ht hp pos
  have close d (hd : d ∈ A) (high : (x a).expo < (x d).expo) : (x b).expo < (x d).expo := by
    rw [e]
    exact h _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hd,high⟩)))
  obtain ⟨fresh,j'⟩ := j.insert_badge b (by rwa [e]) close z
  exact ⟨b,fresh,j',col,v,⟨by rw [exp]; exact ht.2,by rw [exp,e],z⟩⟩

variable {B : Badges} {f : Face} {g : Col → Coin}

structure Trim (x : Badge → Chip) (B : Badges) (f : Face) (g : Col → Coin) : Prop where
  armory : Armory B f (fun c => (g c).1)
  value_eq (b) : b ∈ B → value x b = g b.col
  polished (b) : b ∈ B → Polished x b

lemma stack (j : Jet U x k a A) (M : Mint x)
    (ok : ∀ c ∈ f, g c ∈ M.G ∧ gold (g c)) :
    ∃ B, Trim x B f g ∧ Disjoint A B ∧ Jet U x k a (A ∪ B) := by
  induction f using Finset.induction with
  | empty =>
    exact ⟨∅,⟨⟨rfl,by simp,by simp⟩,by simp,by simp⟩,by simp,by simpa⟩
  | @insert c f n ih =>
    obtain ⟨B,u,d,j'⟩ := ih (fun _ h => ok _ (mem_insert_of_mem h))
    obtain ⟨h,p⟩ := ok c (mem_insert_self ..)
    obtain ⟨b,fresh,j'',rfl,v,s⟩ := j'.grow M c h p
    refine ⟨insert b B,⟨u.armory.expand n (congrArg Prod.fst v),
      (forall_mem_insert ..).mpr ⟨v,u.value_eq⟩,
      (forall_mem_insert ..).mpr ⟨s,u.polished⟩⟩,
      disjoint_insert_right.mpr ⟨fun w => fresh (mem_union_left _ w),d⟩,?_⟩
    rwa [union_insert]

/-- Width in one color. -/
def fund (x : Badge → Chip) (A : Badges) (c : Col) : Coin :=
  ∑ b ∈ A, if b.col = c then value x b else 0

lemma Mint.fund_mem (M : Mint x) (A : Badges) (c : Col) :
    fund x A c ∈ M.G := by
  refine M.G.sum_mem fun b _ => ?_
  split
  · exact M.mem _
  · exact M.G.zero_mem

lemma fund_fst (x : Badge → Chip) (A : Badges) (c : Col) :
    (fund x A c).1 = A.width c := by
  simp [fund,Prod.fst_sum,Badges.width,Badge.width,apply_ite Prod.fst,value]

lemma Trim.fund_eq (u : Trim x B f g) {c} (hc : c ∈ f) : fund x B c = g c := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (u.armory.face.symm ▸ hc)
  unfold fund
  rw [sum_eq_single_of_mem b hb,ite_eq_left rfl,u.value_eq b hb]
  exact fun d hd n => ite_eq_right (fun e => n (u.armory.inj hd hb e))

end Jet

end OAI.NumberTheory.Langlands.LatticeModifications.Point
