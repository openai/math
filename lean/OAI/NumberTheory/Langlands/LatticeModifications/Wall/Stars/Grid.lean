module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Legible

/-!
# A grid lemma for comparing charges

If two packs of picker maps give pointwise the same branch family (with
no repetitions), their summed equivariant operational pulls agree. We
keep support. Method: grid of intersections. And “good comparison locus”
is invariant open, via picker Boolean algebra.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stars

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {T : Reed S} {A B : R.Alg}
  {a : ℕ} {q : Eon} {h : q.Valid S a} {i : R.I}

/-- A picker. -/
public abbrev Ray (T : Reed S) (h : q.Valid S a) (i : R.I) :=
  T.Map (h.reed i Unit)

namespace Ray

public abbrev Gets (u : Ray T h i) (y : T.Y A) (z : h.piece i A) : Prop :=
  palette.Picked (u.f.app y) z ()

public lemma ext {u v : Ray T h i}
    (e : ∀ ⦃A : R.Alg⦄, IsField A → ∀ (y : T.Y A) z, Gets u y z ↔ Gets v y z) : u = v :=
  Reed.Map.eq_of_picked fun _ hA y z () => e hA y z

section
/- Split u by asking whether v picks too. -/

variable (u v : Ray T h i)

private abbrev tone (y : T.Y A) := palette.read (u.f.app y)

private lemma tone_base (y : T.Y A) : (tone u y).base = (tone v y).base :=
  (u.base y).trans (v.base y).symm

private lemma tone_map (y : T.Y A) (φ : A ⟶ B) :
    tone u (T.Y.map φ y) = (tone u y).map φ := by
  unfold tone; rw [u.f.naturality]; exact palette.read_map ..

private def dab (c d : Option Unit) : Option Bool :=
  c.map fun _ => d.isSome

private def duet (y : T.Y A) : Coloring (h.project i) (Option Bool) A where
  base := (tone u y).base
  color φ z e p := dab ((tone u y).color φ z e p)
    ((tone v y).color φ z (by rwa [tone_base v u]) p)
  lc φ z e := (((tone u y).lc φ z e).prodMk ((tone v y).lc φ z (by rwa [tone_base v u]))).comp
    (Function.uncurry dab)
  naturality φ ψ z e p := by rw [Coloring.naturality, Coloring.naturality]

private lemma duet_single (y : T.Y A) : (duet u v y).Single := by
  intro B φ p z w e e'
  simp only [duet, dab, ne_eq, Option.map_eq_none_iff]
  exact palette.single _ φ p z w _ _

private lemma duet_map (y : T.Y A) (φ : A ⟶ B) :
    duet u v (T.Y.map φ y) = (duet u v y).map φ := by
  apply Coloring.ext
  · simp only [duet, tone_map, Coloring.map]
  intro C ψ z e e' p
  simp only [duet, tone_map, Coloring.map]

variable (y : T.Y A) (g : S.Actor T.level A) (ok : g.Fits 0)

private abbrev low : (S.gd q.l).arr A :=
  ⟨(tone u y).base,Shape.Actor.lower u.eqv.le g,ok.lower _⟩

private lemma tone_act (a : (S.gd q.l).arr A) (ea : a = low u y g ok) (ha) :
    tone u (T.act.act g y ok) = Coloring.act (h.ppAct i) a (tone u y) ha := by
  cases ea
  unfold tone
  erw [u.eqv.action]
  exact palette.read_act ..

set_option backward.isDefEq.respectTransparency.types false in
private lemma duet_act :
    duet u v (T.act.act g y ok) = Coloring.act (h.ppAct i) (low u y g ok) (duet u v y) rfl := by
  have eb : low u y g ok = low v y g ok :=
    Reframe.Arrow.ext (tone_base u v y) rfl
  symm
  apply Coloring.act_eq
  · change (tone u _).base = _
    rw [tone_act u y g ok _ rfl rfl]; rfl
  intro B φ z hz e e'
  simp only [duet, tone_act u y g ok _ rfl rfl, tone_act v y g ok _ eb (by rw [eb]; rfl),
    Coloring.color_act]

private def divide (y : T.Y A) : (h.reed i Bool).Y A :=
  palette.write (palette.colorable (u.f.app y)) _ (duet_single u v y)

private lemma read_divide (y : T.Y A) : palette.read (divide u v y) = duet u v y :=
  palette.read_write ..

private lemma divide_base (y : T.Y A) :
    (h.reed i Bool).base.app (divide u v y) = (tone u y).base :=
  congrArg Coloring.base (read_divide u v y)

private def split : T.Map (h.reed i Bool) where
  f := {
    app := divide u v
    naturality := by
      intro A B φ y
      exact palette.read_injective ((read_divide ..).trans
        ((duet_map ..).trans ((palette.read_map ..).trans
          (congrArg (Coloring.map φ) (read_divide ..))).symm)) }
  eqv := by
    refine ⟨u.eqv.le, fun _ => rfl, ?_⟩
    intro A g y ok
    apply palette.read_injective
    let x := divide u v y
    have he : (palette.action (h.ppAct i) Bool).act (low u y g ok) x
        (divide_base u v y).symm =
        (h.reed i Bool).act.act (Shape.Actor.lower u.eqv.le g) x (ok.lower _) :=
      (palette.action (h.ppAct i) Bool).act_congr
        (Reframe.Arrow.ext (divide_base u v y).symm rfl) rfl
    exact (read_divide ..).trans ((duet_act u v y g ok).trans
      (((congrArg palette.read he.symm).trans (palette.read_act ..)).trans
        (Coloring.act_congr _ (read_divide ..))).symm)
  base y := (divide_base u v y).trans (u.base y)

private lemma gets_split (hA : IsField A) (z) (b) :
    palette.Picked ((split u v).f.app y) z b ↔ Gets u y z ∧ (Gets v y z ↔ b = true) := by
  let := hA.toField
  by_cases e : (tone u y).base = (h.project i).app z
  · let p : PrimeSpectrum A := ⊥
    rw [palette.picked_iff hA p (by
      rw [Space.map_id]
      exact (divide_base u v y).trans e), Gets, Gets,
      palette.picked_iff hA p (by rw [Space.map_id]; exact e),
      palette.picked_iff hA p (by rw [Space.map_id]; exact (tone_base v u y).trans e)]
    simp only [split, read_divide, duet, tone, dab]
    cases (palette.read (u.f.app y)).color _ z _ p <;>
      cases (palette.read (v.f.app y)).color _ z _ p <;> cases b <;> simp
  · exact iff_of_false (fun H => e ((divide_base u v y).symm.trans H.over)) (fun H => e H.1.over)

end

private def all (_ : Bool) : Option Unit := some ()
private def bit (b c : Bool) : Option Unit := if c = b then some () else none

variable [ReelBase R] (u v : Ray T h i)

private lemma split_all :
    (split u v).trans (h.fold i all) = u := by
  refine Reed.Map.eq_of_picked fun A hA y z () => ?_
  simp only [Reed.Map.trans, comp_app]
  rw [h.picked_fold i all hA]
  change _ ↔ Gets u y z
  by_cases hv : Gets v y z <;> simp [gets_split u v y hA, all, hv]

private def bitray (b : Bool) : Ray T h i :=
  (split u v).trans (h.fold i (bit b))

private lemma gets_bit (hA : IsField A) (y : T.Y A) (z) (b) :
    Gets (bitray u v b) y z ↔ Gets u y z ∧ (Gets v y z ↔ b = true) := by
  rw [Gets, bitray, Reed.Map.trans]
  simp only [comp_app]
  rw [h.picked_fold i _ hA]
  simp [gets_split u v y hA, bit]

private abbrev meet := bitray u v true

private abbrev minus := bitray u v false

private lemma gets_meet (hA : IsField A) (y : T.Y A) (z) :
    Gets (meet u v) y z ↔ Gets u y z ∧ Gets v y z := by
  simp [meet, gets_bit u v hA]

private lemma meet_comm : meet u v = meet v u :=
  ext <| fun _ hA y z => (gets_meet u v hA y z).trans (and_comm.trans (gets_meet v u hA y z).symm)

private lemma gets_minus (hA : IsField A) (y : T.Y A) (z) :
    Gets (minus u v) y z ↔ Gets u y z ∧ ¬ Gets v y z := by
  simp [minus, gets_bit u v hA]

end Ray
open Set

variable {α β : Type}

@[expose] public def cap {α : Type} (u : T.Map (h.reed i α)) : Set T.Y.Pt :=
  ptMap u.f ⁻¹' h.band i α

private lemma cap_closed [ReelBase R] (u : Ray T h i) :
    IsClosed (cap u) ∧ T.act.gd.Stable (cap u) :=
  ⟨(h.band_closed i _).preimage (continuous_ptMap u.f),
    (h.band_stable i _).preimage u.eqv.map⟩

namespace Ray

public lemma Gets.cap {u : Ray T h i} {y : T.Y A} {z} (e : Gets u y z) (p) :
    point y p ∈ Stars.cap u := by rw [Stars.cap, mem_preimage,ptMap_point]; exact palette.Picked.cap e p

public lemma cap_le (u : Ray T h i) {s : Set T.Y.Pt}
    (h : ∀ ⦃A : R.Alg⦄, IsField A → ∀ (y : T.Y A) z, Gets u y z → ∀ p, point y p ∈ s) : cap u ⊆ s :=
  palette.preimage_cap_subset _ (fun _ hA y z () => h hA y z)

private lemma miss [Finite α] [ReelBase R] (u : Ray T h i) (v : α → Ray T h i) :
    ∃ w : Ray T h i, ∀ ⦃A : R.Alg⦄, IsField A → ∀ (y : T.Y A) z,
      (Gets w y z ↔ Gets u y z ∧ ¬∃ j, Gets (v j) y z) := by
  classical
  suffices ∀ s : Finset α, ∃ w : Ray T h i, ∀ ⦃A : R.Alg⦄, IsField A → ∀ (y : T.Y A) z,
      (Gets w y z ↔ Gets u y z ∧ ¬∃ j ∈ s, Gets (v j) y z) by
    cases nonempty_fintype α
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨u, by simp⟩
  | insert j s _ ih =>
    obtain ⟨w,e⟩ := ih
    refine ⟨minus w (v j), fun A hA y z => ?_⟩
    rw [gets_minus _ _ hA, e hA]
    simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left]
    rw [not_or, and_assoc]; exact and_congr_right (fun _ => and_comm)

end Ray
open Ray

@[expose] public def Clean (u : α → Ray T h i) (y : T.Y A) (z : h.piece i A) : Prop :=
  ∀ j k, Gets (u j) y z → Gets (u k) y z → j = k

@[expose] public def Gleam (u : α → Ray T h i) (v : β → Ray T h i) (y : T.Y A)
    (z : h.piece i A) : Prop :=
  Clean u y z ∧ ((∃ j, Gets (u j) y z) → ∃ k, Gets (v k) y z)

@[expose] public def Match (u : α → Ray T h i) (v : β → Ray T h i) (y : T.Y A)
    (z : h.piece i A) : Prop :=
  Gleam u v y z ∧ Gleam v u y z

variable [ReelBase R]

private lemma bad [Finite β] (u : α → Ray T h i) (v : β → Ray T h i) :
    ∃ w : α ⊕ { jk : α × α // jk.1 ≠ jk.2 } → Ray T h i,
      ∀ ⦃A : R.Alg⦄, IsField A → ∀ (y : T.Y A) z, Gleam u v y z ↔ ∀ k, ¬ Gets (w k) y z := by
  choose w ew using fun j => miss (u j) v
  refine ⟨Sum.elim w (fun jk => meet (u jk.val.1) (u jk.val.2)), fun A hA y z => ?_⟩
  rw [Sum.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, ew _ hA, gets_meet _ _ hA]

  constructor
  · intro e
    exact ⟨fun _ p => p.2 (e.2 ⟨_,p.1⟩), fun jk p => jk.property (e.1 _ _ p.1 p.2)⟩
  · rintro ⟨e,f⟩
    refine ⟨fun j k p q => of_not_not fun h => f ⟨(j,k),h⟩ ⟨p,q⟩, ?_⟩
    rintro ⟨j,p⟩
    exact of_not_not fun h => e j ⟨p,h⟩

/-- An invariant open grid locus containing everything on which the
pointwise comparison succeeds after field extensions. -/
public lemma open_match [Finite α] [Finite β] (u : α → Ray T h i) (v : β → Ray T h i) :
    ∃ U : Set T.Y.Pt, IsOpen U ∧ T.act.gd.Stable U ∧
      (∀ ⦃A : R.Alg⦄, IsField A → ∀ (y : T.Y A) p, point y p ∈ U → ∀ z, Match u v y z) ∧
      ∀ ⦃A : R.Alg⦄ (y : T.Y A),
        (∀ ⦃B : R.Alg⦄, IsField B → ∀ φ : A ⟶ B,
          ∃ (C : R.Alg) (_ : IsField C) (ψ : B ⟶ C), ∀ z,
            Match u v (T.Y.map (φ ≫ ψ) y) z) →
        ∀ p, point y p ∈ U := by
  obtain ⟨m,em⟩ := bad u v
  obtain ⟨n,en⟩ := bad v u
  let w := Sum.elim m n

  have eq {A : R.Alg} (hA : IsField A) (y : T.Y A) (z) :
      Match u v y z ↔ ∀ k, ¬ Gets (w k) y z := by
    rw [Match, em hA, en hA]
    symm; exact Sum.forall
  refine ⟨(⋃ k, cap (w k))ᶜ, (isClosed_iUnion_of_finite (fun k => (cap_closed _).1)).isOpen_compl, ?_, ?_, ?_⟩
  · intro x
    simp only [mem_compl_iff, mem_iUnion]
    exact not_congr (exists_congr fun k => (cap_closed _).2 x)
  · intro A hA y p hy z
    exact (eq hA y z).mpr fun k e => hy (mem_iUnion.mpr ⟨k,e.cap p⟩)
  · intro A y hy p hh
    obtain ⟨k,hh⟩ := mem_iUnion.mp hh
    rw [cap, mem_preimage, ptMap_point] at hh
    obtain ⟨_,es⟩ := mem_iUnion.mp hh
    obtain ⟨B,hB,φ,_,_,z,e⟩ := palette.exists_picked es
    obtain ⟨C,hC,ψ,E⟩ := hy hB φ
    apply (eq hC _ _).mp (E ((h.piece i).map ψ z)) k
    rw [Gets, Space.Hom.naturality, Space.map_comp]
    exact e.map ψ

open Mint

section
omit [ReelBase R]

public structure Seat (T : Reed S) where
  cap : Set T.Y.Pt
  closed : IsClosed cap
  stable : T.act.gd.Stable cap

public abbrev Seat.node (s : Seat T) : Node R.k :=
  ⟨T.Y,T.act.gd,s.cap,s.closed,s.stable⟩

namespace Seat

variable {U V : Reed S}
@[expose] public def map (s : Seat T) (t : Seat U) (u : T.Map U)
    (le : ptMap u.f ⁻¹' t.cap ⊆ s.cap) : s.node.Map t.node :=
  ⟨_,u.eqv.map,le⟩

private lemma map_ext {X Y : Node R.k} {u v : X.Map Y} (e : u.f = v.f)
    (d : u.map.arr = v.map.arr) : u = v := by
  cases u; cases v; cases e; rename_i f g h k i
  cases g; cases k; cases d; rfl

public lemma trans (s : Seat T) (t : Seat U) (p : Seat V)
    (u : T.Map U) (v : U.Map V) (le le' le'') :
    map s p (u.trans v) le'' = (map s t u le).trans (map t p v le') :=
  map_ext rfl (hom_ext fun _ _ => Reframe.Arrow.ext rfl (Shape.Actor.lower_lower ..).symm)
end Seat
end

public abbrev band (h : q.Valid S a) (i : R.I) (α : Type) [Finite α] : Seat (h.reed i α) :=
  ⟨_,h.band_closed i α,h.band_stable i α⟩

public abbrev bill [Finite α] (s : Seat T) (u : T.Map (h.reed i α))
    (le : cap u ⊆ s.cap) : s.node.Map (h.node i α) :=
  s.map (band ..) u le

namespace Ray

variable (s : Seat T)

omit [ReelBase R] in
private lemma split_le (u v : Ray T h i) : cap (split u v) ⊆ cap u :=
  palette.preimage_cap_subset _ (fun _ hA y z b e =>
    ((gets_split u v y hA z b).mp e).1.cap)

private lemma minus_le (u v : Ray T h i) : cap (minus u v) ⊆ cap u :=
  cap_le _ (fun _ hA y z e => ((gets_minus u v hA y z).mp e).1.cap)

variable [ChowBM R.k] [Biv (Space R.k)] (x : (h.node i Unit).E)
open Classical in
private def fee (u : Ray T h i) : s.node.E :=
  if le : cap u ⊆ s.cap then (bill s u le).pull x else 0

private lemma fee_apply (u : Ray T h i) (le : cap u ⊆ s.cap) :
    fee s x u = (bill s u le).pull x := dite_eq_left le

variable [Mint.EAPI R.k]

private lemma fee_fold (u : T.Map (h.reed i Bool)) (le : cap u ⊆ s.cap) (c) :
    fee s x (u.trans (h.fold i c)) = (bill s u le).pull ((h.recolor i c).pull x) := by
  let z := (bill s u le).trans (h.recolor i c)
  have H : bill s (u.trans (h.fold i c)) z.sub = z :=
    Seat.trans s (band h i Bool) (band h i Unit) u (h.fold i c) le (h.fold_band i c) z.sub
  rw [fee_apply s x (u.trans (h.fold i c)) z.sub,H]
  exact Node.Map.pull_trans (bill s u le) (h.recolor i c) x

variable [ReelLegend R] [ReelLegible R]

private lemma fee_split (u v : Ray T h i) (le : cap u ⊆ s.cap) :
    fee s x u = fee s x (minus u v) + fee s x (meet u v) := by
  have z := fee_fold s x (split u v) ((split_le u v).trans le)
  have e := z all
  rw [split_all] at e
  rw [e, minus,meet,bitray,bitray,z,z,
    h.recolor_mix i (c := all) (d := bit false) (e := bit true) rfl rfl rfl rfl x, map_add]

private lemma fee_empty (u : Ray T h i) (le : cap u ⊆ s.cap)
    (h : ∀ ⦃A : R.Alg⦄, IsField A → ∀ (y : T.Y A) z, ¬ Gets u y z) :
    fee s x u = 0 := by
  have e := fee_split s x u u le
  have a : meet u u = u := ext fun _ hA y z => (gets_meet _ _ hA y z).trans and_self_iff
  have b : minus u u = u :=
    ext fun _ hA y z => (gets_minus _ _ hA y z).trans (and_iff_left (h hA y z))
  rw [a,b] at e
  exact add_right_cancel (e.symm.trans (zero_add _).symm)

private lemma fee_cover (v : β → Ray T h i)
    (cv : ∀ ⦃A : R.Alg⦄, IsField A → ∀ (y : T.Y A) z, Clean v y z)
    (I : Finset β) (u : Ray T h i) (le : cap u ⊆ s.cap)
    (c : ∀ ⦃A : R.Alg⦄, IsField A → ∀ (y : T.Y A) z, Gets u y z →
        ∃ j ∈ I, Gets (v j) y z) :
    fee s x u = ∑ j ∈ I, fee s x (meet u (v j)) := by
  classical
  induction I using Finset.induction_on generalizing u with
  | empty =>
    rw [Finset.sum_empty]
    exact fee_empty s x u le (by simpa using c)
  | insert j I hj ih =>
    have e : fee s x (minus u (v j)) = ∑ k ∈ I, fee s x (meet u (v k)) := by
      refine (ih (minus u (v j)) ((minus_le ..).trans le) ?_).trans ?_
      · intro A hA y z g
        rw [gets_minus _ _ hA] at g
        obtain ⟨k,hk,f⟩ := c hA y z g.1
        rcases Finset.mem_insert.mp hk with rfl|p
        · exact (g.2 f).elim
        exact ⟨k,p,f⟩
      refine Finset.sum_congr rfl fun k hk => congrArg (fee s x) (ext fun A hA y z => ?_)
      rw [gets_meet _ _ hA, gets_meet _ _ hA, gets_minus _ _ hA]
      exact and_congr_left (fun ek => and_iff_left (fun ej => hj (cv hA y z k j ek ej ▸ hk)))
    rw [fee_split s x u (v j) le, e, Finset.sum_insert hj, add_comm]

end Ray

@[expose] public def Full (u : α → Ray T h i) (v : β → Ray T h i) : Prop :=
  ∀ ⦃A : R.Alg⦄, IsField A → ∀ (y : T.Y A) z, Match u v y z

omit [ReelBase R] in
public lemma Full.sub {u : α → Ray T h i} {v : β → Ray T h i} (e : Full u v)
    {s : Set T.Y.Pt} (l : ∀ k, cap (v k) ⊆ s) (j) : cap (u j) ⊆ s := by
  refine cap_le _ fun _ hA y z p t => ?_
  obtain ⟨k,q⟩ := (e hA y z).1.2 ⟨j,p⟩
  exact l k (q.cap t)

variable [ChowBM R.k] [Biv (Space R.k)] [Mint.EAPI R.k] [ReelLegend R] [ReelLegible R]
variable [Fintype α] [Fintype β]

private lemma Full.sum {u : α → Ray T h i} {v : β → Ray T h i} (e : Full u v)
    (s : Seat T) (l : ∀ j, cap (u j) ⊆ s.cap) (x : (h.node i Unit).E) :
    (∑ j, (bill s (u j) (l j)).pull x) = ∑ j, ∑ k, fee s x (meet (u j) (v k)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (fee_apply s x (u j) (l j)).symm.trans (fee_cover s x v
    (fun _ hA y z => (e hA y z).2.1) _ _ (l j) ?_)
  intro A hA y z p
  simpa using (e hA y z).1.2 ⟨j,p⟩

/-- The grid lemma. -/
public lemma Full.agree {u : α → Ray T h i} {v : β → Ray T h i} (e : Full u v)
    (s : Seat T) (l : ∀ k, cap (v k) ⊆ s.cap) (x : (h.node i Unit).E) :
    (∑ j, (bill s (u j) (e.sub l j)).pull x) = ∑ k, (bill s (v k) (l k)).pull x := by
  have g : Full v u := fun _ hA y z => (e hA y z).symm
  rw [e.sum s (e.sub l), g.sum s l, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => congrArg (fee s x) (meet_comm (u j) (v k))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stars
