module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Map
public import OAI.NumberTheory.Langlands.LatticeModifications.EdgeMap
public import OAI.NumberTheory.Langlands.After

/-!
# Mosaic chains on rigidified lattices

At perfect ring points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}
  {R : Type} [CommRing R]


lemma Step.rel_iff_at {X : Type} (D : ℕ → X → X → Prop) (s : Step n E) (x y : E → X) :
    Step.Rel D s x y ↔ ∀ e, Step.At D s e (x e) (y e) := by
  constructor
  · intro h e
    rw [Step.At]
    split
    · subst e; exact h.active
    · exact h.inactive _ (Ne.symm (by assumption))
  · intro h
    have ha := h s.factor
    rw [Step.At, ite_eq_left rfl] at ha
    exact ⟨ha, fun e he => (at_idle D he.symm).mp (h e)⟩

def Lats.sub (x : Lats p n E R) (e : E) := (x e).sub

lemma Lats.sub_injective : Function.Injective (Lats.sub (p := p) (n := n) (E := E) (R := R)) :=
  fun _ _ h => funext fun _ => Lat.sub_injective (congrFun h _)

local notation "z" => (p : WittVector p R)
local notation "π" => WittVector.constantCoeff

lemma Lats.edge_iff_at (s : Step n E) (x y : Lats p n E R) :
    Edge s x y ↔ ∀ e, Step.At (IsModification z π) s e (x.sub e) (y.sub e) :=
  (Step.rel_iff_at ..).trans (forall_congr' fun _ =>
    (Step.at_embedding _ Lat.sub_injective (fun _ _ _ => Iff.rfl)).symm)

variable {w : List (Step n E)}

namespace Chain

def placements (x : Chain p w R) : Mosaic.Placements w (Lat.Sub p n R) :=
  fun v => (x.v v.val).sub

lemma placements_zero (x : Chain p w R) : x.placements 0 = x.src.sub := by simp [placements]

lemma placements_last (x : Chain p w R) :
    x.placements (Fin.last _) = x.tgt.sub := by simp [placements]

lemma placements_injective :
    Function.Injective (placements (p := p) (w := w) (R := R)) :=
  fun _ _ h => Path.ext_of_le fun i hi =>
    Lats.sub_injective (congrFun h ⟨i, Nat.lt_succ_of_le hi⟩)

lemma follows (x : Chain p w R) : Mosaic.Follows z π x.placements :=
  ⟨fun _ _ => Lat.rank _, fun i => (Lats.edge_iff_at ..).mp (x.edge _ i.isLt)⟩

lemma exists_placements (X : Mosaic.Placements w (Lat.Sub p n R))
    (hl : ∀ v e, ∃ L : Lat p n R, L.sub = X v e)
    (hf : Mosaic.Ranks X → Mosaic.Follows z π X) :
    ∃ x : Chain p w R, x.placements = X := by
  choose L h using hl
  have hf' := hf (fun v e => by rw [← h]; exact Lat.rank _)
  let v (i : ℕ) : Lats p n E R :=
    if hi : i ≤ w.length then L ⟨i, Nat.lt_succ_of_le hi⟩ else L (Fin.last _)
  have hv (j : Fin (w.length+1)) : (v j.val).sub = X j := by
    unfold v
    rw [ dite_eq_left (Nat.le_of_lt_succ j.isLt)]
    exact funext (h j)
  exact ⟨{
    src := v 0
    tgt := L (Fin.last _)
    v := v
    v_zero := rfl
    v_last i hi := by
      unfold v
      split
      · have : i = w.length := by omega
        subst i; rfl
      · rfl
    edge i hi := by
      let j : Fin w.length := ⟨i,hi⟩
      change Lats.Edge (w.get j) (v j.castSucc.val) (v j.succ.val)
      rw [Lats.edge_iff_at, hv, hv]
      exact hf'.edge _
  }, funext hv⟩

end Chain

namespace Mosaic

/-- Flags over residue modules. -/
abbrev LFlags (a : Mosaic w) (L : Lats p n E R) := a.Flags π L.sub

/-- Center condition on chains. -/
def Centered (a : Mosaic w) (x : Chain p w R) : Prop :=
  a.Returns (Lat.inverts_p ..) x.placements

variable [ZeroCast R p] [PerfectRing R p] {a : Mosaic w} {L : Lats p n E R}

lemma exists_toChain (F : a.LFlags L) :
    ∃ x : Chain p w R, Assembled (Lat.inverts_p ..) F x.placements := by
  have ha := assembled (leg_p ..) (Lat.inverts_p ..) F
  obtain ⟨x, hx⟩ := Chain.exists_placements _
    (ha.vertices (leg_p ..) (P := fun _ M => ∃ l : Lat p n R, l.sub = M)
      (fun _ => ⟨_, rfl⟩)
      (by rintro e i M ⟨l,rfl⟩; exact ⟨_, (l.shift_sub i).symm⟩)
      (fun e _ _ h => ⟨(L e).after h, rfl⟩))
    (ha.follows (leg_p ..))
  exact ⟨x, by rw [hx]; exact ha⟩

/-- Chain associated to mosaic flags. -/
def toChain (F : a.LFlags L) : Chain p w R :=
  (exists_toChain F).choose

lemma assembled_toChain (F : a.LFlags L) :
    Assembled (Lat.inverts_p ..) F (toChain F).placements :=
  (exists_toChain F).choose_spec

lemma centered_toChain (F : a.LFlags L) : a.Centered (toChain F) :=
  (assembled_toChain F).boundary.returns

lemma placements_toChain (F : a.LFlags L) :
    (toChain F).placements = assemble (leg_p ..) (Lat.inverts_p ..) F :=
  (assembled_toChain F).eq_assemble _

@[simp] lemma src_toChain (F : a.LFlags L) : (toChain F).src = L :=
  Lats.sub_injective ((Chain.placements_zero _).symm.trans (assembled_toChain F).boundary.zero)

@[simp] lemma tgt_toChain (F : a.LFlags L) : (toChain F).tgt = L :=
  Lats.sub_injective ((Chain.placements_last _).symm.trans (assembled_toChain F).boundary.last)

lemma Centered.exists_flags {x : Chain p w R} (hx : a.Centered x) (hl : x.src = L) :
    ∃ F : a.LFlags L, toChain F = x := by
  subst L
  obtain ⟨F, hF⟩ := Returns.exists_assemble (leg_p ..) hx x.follows x.placements_zero
  exact ⟨F, Chain.placements_injective ((placements_toChain F).trans hF)⟩

lemma toChain_injective : Function.Injective (toChain (a := a) (L := L)) := by
  intro F G e
  apply assemble_injective (leg_p ..) (Lat.inverts_p ..)
  rw [← placements_toChain, ← placements_toChain, e]

lemma Centered.tgt {x : Chain p w R} (hx : a.Centered x) : x.tgt = x.src := by
  generalize h : x.src = L'
  obtain ⟨F, rfl⟩ := hx.exists_flags h
  exact tgt_toChain F

variable {S : Type} [CommRing S] [ZeroCast S p] [PerfectRing S p] (f : R →+* S)

omit [ZeroCast R p] [PerfectRing R p] in
lemma Centered.baseChange {x : Chain p w R} (hx : a.Centered x) :
    a.Centered (x.baseChange f) :=
  Returns.span (map_natCast _ _) (fun _ => Lat.mapVec f)
    (Lat.inverts_p ..) (Lat.inverts_p ..) x.placements hx

def LFlags.baseChange (F : a.LFlags L) : a.LFlags (L.map f) :=
  fun b => FlagPoint.map (((L b.val.factor).isBC_baseMap f).change (τ := f) rfl) (F b)

lemma baseChange_toChain (F : a.LFlags L) :
    (toChain F).baseChange f = toChain (F.baseChange f) := by
  apply Chain.placements_injective
  rw [placements_toChain]
  change (fun v e => spanMap (Lat.mapVec f) ((toChain F).placements v e)) = _
  rw [placements_toChain]
  exact span_assemble (map_natCast _ _) (fun _ => Lat.mapVec f) _ _ _ _ (τ := f) rfl
    (L' := (L.map f).sub)
    (fun _ _ h => mem_spanMap h)
    (fun e => (L e).isBC_baseMap f) F

end Mosaic
end OAI.NumberTheory.Langlands.LatticeModifications
