module

public import OAI.NumberTheory.Langlands.Mark.Carries
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Local.Locality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Fresh

/-!
# Placements: permutation, fresh, swap
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mark

open ArithmeticIntersections.Packet
open scoped Pointwise

variable {s : Set Wire} {x y : Config} {A : Type}

theorem agree_smul_iff (g : Sym) :
    Agree (g • s) x y ↔ Agree s (g⁻¹ • x) (g⁻¹ • y) := by
  simp only [Agree, smul_config_apply]
  exact Set.forall_mem_image

namespace Place

instance : MulAction Sym (Place A) where
  smul g p := {
    wires := g • p.wires
    finite := p.finite.image _
    marker := by rintro _ ⟨w, h, rfl⟩; exact p.marker w h
    read := fun x => p (g⁻¹ • x)
    eq_iff := p.eq_iff.trans (agree_smul_iff g).symm
    surj := p.surj.comp (MulAction.surjective _)
  }
  one_smul p := Place.ext (one_smul _ _) (funext fun x =>
    congrArg p (by rw [inv_one, one_smul]))
  mul_smul g g' p := Place.ext (mul_smul _ _ _) (funext fun x =>
    congrArg p (by rw [mul_inv_rev, mul_smul]))

@[simp] theorem wires_smul (g : Sym) (p : Place A) : (g • p).wires = g • p.wires := rfl
@[simp] theorem smul_apply (g : Sym) (p : Place A) (x) : (g • p) x = p (g⁻¹ • x) := rfl

/-- Singleton wire. -/
def single (w : Wire) (h : IsMarker w.tag) : Place (Alpha w.tag) where
  wires := {w}
  finite := Set.finite_singleton _
  marker := by simpa
  read x := x w
  eq_iff := by simp [Agree]
  surj a := by
    classical
    exact ⟨⟨Function.update (fun _ => 0) w a⟩, by simp⟩

theorem exists_disjoint (A : Type) [Finite A] [Nonempty A] (hs : Local s) :
    ∃ p : Place A, Disjoint p.wires s := by
  let := Fintype.ofFinite A
  have := Fintype.card_pos (α := A)
  rcases eq_or_lt_of_le (show 1 ≤ Fintype.card A from this) with h | h
  · exact ⟨unit.trans (Fintype.equivOfCardEq ((Fintype.card_unit).trans h)),
      Set.empty_disjoint _⟩
  · obtain ⟨w, hw, hw'⟩ := hs.exists_notMem (tag (Fintype.card A - 2))
    have he : Fintype.card (Alpha w.tag) = Fintype.card A := by
      unfold Alpha; rw [Fintype.card_fin, hw, size_tag, Nat.sub_add_cancel h]
    exact ⟨(single w ⟨_, hw.symm⟩).trans (Fintype.equivOfCardEq he),
      Set.disjoint_singleton_left.mpr hw'⟩

instance [Finite A] [Nonempty A] : Nonempty (Place A) :=
  ⟨(exists_disjoint A .empty).choose⟩

/-- Joint alphabet of wires. -/
abbrev Alphabet (s : Set Wire) := ∀ w : s, Alpha (w : Wire).tag

def ofWires (hs : s.Finite) (hm : ∀ w ∈ s, IsMarker w.tag) : Place (Alphabet s) where
  wires := s
  finite := hs
  marker := hm
  read x w := x w
  eq_iff := ⟨fun h w hw => congrFun h ⟨w, hw⟩, fun h => funext fun w => h w w.2⟩
  surj := by
    classical
    intro a
    exact ⟨⟨fun w => if h : w ∈ s then a ⟨w, h⟩ else 0⟩,
      funext fun w => dite_eq_left w.2⟩

theorem finite_type (p : Place A) : Finite A := by
  have := p.finite.to_subtype
  exact Finite.of_equiv _ (exists_trans (ofWires p.finite p.marker) p rfl).choose

/-- Circuit swapping two disjoint placements. -/
def swap (p q : Place A) (h : Disjoint p.wires q.wires) : Circuit :=
  (p.prod q h).gate (Equiv.prodComm A A)

theorem moves_swap (p q : Place A) (h) : Moves (p.wires ∪ q.wires) (p.swap q h) :=
  (p.prod q h).moves_gate _

private theorem compl_eq {t : Set Wire} (d : Disjoint s t) :
    sᶜ = t ∪ (s ∪ t)ᶜ := by
  rw [Set.compl_union, ← Set.sdiff_eq, Set.union_sdiff_self]
  exact (Set.union_eq_right.mpr (Set.subset_compl_iff_disjoint_left.mpr d)).symm

theorem sends_prod_left {B} {p q : Place A} {r t : Place B} {c} {d e}
    (h : (p.prod r d).Sends (q.prod t e) c) : p.Sends q c := by
  have ht x : t (c x) = r x := congrArg Prod.snd (h.read x)
  refine ⟨fun x => congrArg Prod.fst (h.read x), ?_⟩
  intro x y
  rw [compl_eq d, compl_eq e, agree_union, agree_union,
    ← t.eq_iff, ht, ht, r.eq_iff]
  exact and_congr_right fun _ => h.compl

theorem trans_prodComm {B} (p : Place A) (q : Place B) (d) :
    (p.prod q d).trans (Equiv.prodComm ..) = q.prod p d.symm :=
  Place.ext (Set.union_comm _ _) rfl

theorem sends_prod_right {B} {p q : Place A} {r t : Place B} {c} {d e}
    (h : (p.prod r d).Sends (q.prod t e) c) : r.Sends t c := by
  have k := h.transEquiv (Equiv.prodComm ..)
  rw [trans_prodComm, trans_prodComm] at k
  exact sends_prod_left k

theorem sends_swap (p q : Place A) (h) : p.Sends q (p.swap q h) := by
  have k := (p.prod q h).sends_gate (Equiv.prodComm ..)
  rw [trans_prodComm] at k
  exact sends_prod_right k

theorem exists_sends_away (p q : Place A) (hs : Local s)
    (hp : Disjoint p.wires s) (hq : Disjoint q.wires s) :
    ∃ c, p.Sends q c ∧ Moves sᶜ c := by
  have := p.finite_type
  have : Nonempty A := ⟨p default⟩
  obtain ⟨r, d⟩ := exists_disjoint A (hs.union (.of_finite (p.finite.union q.finite)))
  obtain ⟨hr, d⟩ := Set.disjoint_union_right.mp d
  obtain ⟨dp, dq⟩ := Set.disjoint_union_right.mp d
  exact ⟨_, (p.sends_swap r dp.symm).trans (r.sends_swap q dq),
    Moves.mul ((r.moves_swap ..).mono (Set.subset_compl_iff_disjoint_right.mpr
      (Set.disjoint_union_left.mpr ⟨hr, hq⟩))) ((p.moves_swap ..).mono
        (Set.subset_compl_iff_disjoint_right.mpr (Set.disjoint_union_left.mpr ⟨hp, hr⟩)))⟩

theorem exists_sends (p q : Place A) : ∃ c, p.Sends q c :=
  let ⟨_, hc, _⟩ := p.exists_sends_away q .empty (Set.disjoint_empty _) (Set.disjoint_empty _)
  ⟨_, hc⟩

end Place
end OAI.NumberTheory.Langlands.Mark
