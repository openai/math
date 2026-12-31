module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Patch
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-! # Fresh supply on a leading lane -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge

open Supply Filter Aglet

variable {I : Type} {M : Machine I}

/-- Usual seed stock. -/
structure Soil (H : Hedge M) : Prop where
  inflate : Inflating H.st.U H.st.K
  lane : ∃ l, Leading H.st.U H.st.K H.st.F l
  role : HasRole H.st.U H.roles

/-- For restriction to a subdeck and subset of roles:
one leading lane retained intact. -/
structure Subsoil (H : Hedge M) (B : I → Tokens) (r : Roles I) : Prop where
  inflate : Inflating H.st.U H.st.K
  lane : ∃ l, Leading H.st.U H.st.K H.st.F l ∧
    ∀ᶠ i in H.st.U.f, (l i).tokens ⊆ B i
  role : HasRole H.st.U r
  roles : ∀ᶠ i in H.st.U.f, r i ⊆ H.roles i

def leaves (B : I → Tokens) (r : Roles I) (i : I) (w : Tokens) :=
  w ⊆ B i ∧ ∀ t ∈ w, t.addr.role ∈ r i

def Keeps (H : Hedge M) (B : I → Tokens) (r : Roles I) (x : Aglet I) :=
  ∀ᶠ i in H.st.U.f, leaves B r i (x.w i)

variable {H : Hedge M} {B : I → Tokens} {r : Roles I}

theorem Subsoil.fill (s : H.Subsoil B r) {A} (u : H.Using A) (w)
    (p : H.st.F.supports w) :
    ∃ x m, H.Red x m A ∧ x.width = w ∧
      (∀ᶠ i in H.st.U.f, leaves B r i (x.w i) ∧ x.year i = w) := by
  obtain ⟨l,h,sub⟩ := s.lane
  obtain ⟨j,q,f⟩ := s.role.supply h.1
  let b i := (A i).nextBatch + H.st.batch
  have g : Pocket H.st.U l b :=
    (h.nextBatch u.spare.batchSpare u.valid).add_const h.1 _
  have late := h.later u.valid
    (g.le.mono fun _ e => ⟨Nat.le_add_right _ _,e⟩) q.le
  have d := h.drawer g q f
  let z i := (l i).ammo (b i) (j i) H.st.F w
  let m i := (l i).marker H.st.F (b i) (j i)
  let x : Aglet I := ⟨fun i => z i ∪ (m i).word,w⟩
  obtain ⟨uz,k⟩ := d.ammo (Wallet.const h.1 p)
  obtain ⟨um,n⟩ := d.marker h.1
  have ux : Usage H.st.U H.st.K H.st.F r x.w := uz.union um
  have ok : ∀ᶠ i in H.st.U.f,
      (H.st.K i).Before (A i) (x.w i) ∧
      (H.st.K i).Marked (x.w i) (m i) ∧
      leaves B r i (x.w i) ∧ x.year i = w := by
    filter_upwards [g.le,q.le,k,n,ux.roles,late,sub] with i bl jl k n ro l s
    have e : (H.st.K i).Before (z i) (m i).word :=
      Lane.unmarked_before k.1 k.2.1 _ _ 0
    have v := Finset.union_subset k.1 n
    refine ⟨l.mono le_rfl v, e.marked,
      ⟨v.trans ((Lane.cell_subset bl jl).trans s),ro⟩,?_⟩
    change (z i ∪ (m i).word).width = _
    rw [Tokens.width_union e.disjoint, Marker.width, add_zero]
    exact k.2.2
  refine
    ⟨x,m,⟨⟨?_,(Approaches.const p).congr (ok.mono fun _ e => e.2.2.2.symm)⟩,
      ok.mono (fun _ e => e.1), ?_⟩,rfl,ok.mono fun _ e => e.2.2⟩
  · exact ux.enlarge (.of_forall fun _ => le_rfl) le_rfl s.roles
  · exact ok.mono fun _ e => ⟨Lane.marker_for .., fun _ => Nat.le_add_left .., e.2.1⟩


def Subsoil.patch (s : H.Subsoil B r) : H.Patch (H.Keeps B r) where
  add _ _ x y _ := by
    filter_upwards [x,y] with i u v
    refine ⟨Finset.union_subset u.1 v.1,fun t e =>
      (Finset.mem_union.mp e).elim (u.2 t) (v.2 t)⟩
  inflate := s.inflate
  ad := leaves B r
  fill := s.fill
  const _ h := h.mono fun _ e => e.1
  slack _ N t := ⟨N,t,.of_forall (fun _ => le_rfl),fun _ _ h => h.mono fun _ e => e.1⟩

theorem Soil.subsoil (s : H.Soil) :
    H.Subsoil (fun i => (H.st.K i).tokens) H.roles :=
  let ⟨l,h⟩ := s.lane
  ⟨s.inflate,⟨l,h,h.2.mono fun _ e => e.has.1⟩,s.role,.of_forall fun _ => le_rfl⟩

def Soil.patch (s : H.Soil) : H.Patch (fun _ => True) :=
  { s.subsoil.patch with
    add := fun _ _ _ _ _ => trivial
    const := fun _ _ => trivial
    slack := fun _ N t => ⟨N,t,.of_forall (fun _ => le_rfl),fun _ _ _ => trivial⟩ }

theorem Soil.mk_stocked (h : WellStocked H.st.U H.st.K H.st.F)
    (k : HasRole H.st.U H.roles) : H.Soil :=
  let ⟨l,e⟩ := h.has_heading
  ⟨h.inflating,⟨l,e.leading⟩,k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
