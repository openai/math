module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Parlay
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.LinkProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Glide
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Plank.PlankCover

/-!
## Clearing a parlay

Similar to Teller Clearance for a single leg, but we need
probes simultaneously throughout a comparison. Even though we can
go through a corner tester to compare earnings, here we want the
individual pencils themselves to have been transferred across.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Plank

/-- Any compact of the price tube sits in a single full positive plank's price tube. -/
theorem tube_cover {ι} [Finite ι] {L : Lab ι} {S} (h : IsCompact S)
    (k : S ⊆ L.tube) :
    ∃ p : Plank ι, p.Full ∧ p.All (fun x => L.Pos (qr x)) ∧ S ⊆ p.cone.tube := by
  let P := {p : Plank ι // p.Full ∧ p.All (fun x => L.Pos (qr x))}
  have : Nonempty P := by obtain ⟨p,hp⟩ := exists_full L; exact ⟨⟨p,hp⟩⟩
  have cover : S ⊆ ⋃ p : P, p.1.cone.tube := fun _ hz => by
    obtain ⟨p,f,a,m⟩ := exists_cover (k hz)
    exact Set.mem_iUnion.mpr ⟨⟨p, f, a⟩,m⟩
  have dir : Directed (· ⊆ ·) (fun p : P => p.1.cone.tube) := by
    intro p q
    exact ⟨⟨_,p.2.1.mono le_sup_left,p.2.2.sup q.2.2⟩,
      fun _ => p.2.1.pos_le_of_le le_sup_left _,
      fun _ => q.2.1.pos_le_of_le le_sup_right _⟩
  obtain ⟨p,t⟩ := h.elim_directed_cover _ (fun _ => Lab.open_tube _) cover dir
  exact ⟨p.1,p.2.1,p.2.2,t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Plank

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open Lab Wall PIT Emission Supply Probe

variable [Serre.Available.{0}]

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
    {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U G) (x.wide p n) Q}
    {b : x.Buttons} {j : ℕ → ℕ}
    {f : Counter.Map C P} {g : Counter.Map C Q} {σ : Type} [Fintype σ]

namespace Parlay

def wheelhouse (I : Type) (C : Counter S'' F) (v : σ → C.ι → ℚ) :
    σ → ℚ →+ Entry I C.Yaw :=
  fun i => rate (C.ledger.width (v i)) (C.ledger.yaw (v i))

omit [Serre.Available] [Fintype σ] in
lemma wheelhouse_compass (v : σ → C.ι → ℚ) :
    compass C.ledger.heading (wheelhouse I C v) = (⟨0,v⟩ : Stencil σ C.ι) := by
  refine Stencil.ext C.ledger.label_zero (funext fun i => ?_)
  change C.ledger.label (1 • _) (1 • _) = v i
  rw [one_smul,one_smul,Ledger.label_self]

omit [Serre.Available] [Fintype σ] in
lemma wheelhouse_support (v : σ → C.ι → ℚ) (i) :
    F.supports (wheelhouse I C v i 1).width := by
  change F.supports ((1 : ℚ) • _)
  rw [one_smul]
  exact C.ledger.supports_width _

lemma wheelhouse_route (v : σ → C.ι → ℚ)
    (r : E.Fits b j) (l : g.Incl) (w) :
    (compass E.paint.head
      (fun i => forward g.yaw.toAddMonoidHom (wheelhouse I C v i))).route w =
      g.route ((⟨0,v⟩ : Stencil σ C.ι).route w) := by
  rw [← wheelhouse_compass (I := I)]
  exact fee_route l r.healthy _ (wheelhouse_support v) w

def Clearing (D : Deposit (m.station U F) (x.wide p m) P)
    (E : Deposit (n.station U G) (x.wide p n) Q)
    (f : Counter.Map C P) (g : Counter.Map C Q) (t : ℚ →+ Entry I C.Yaw) : Prop :=
  ∃ (p : Forge (x.machine m)) (q : p.Revision (x.machine n).R),
    p.Stocks D.paint.edict.st D.paint.edict.guard ∧
    p.Backs (forward f.yaw.toAddMonoidHom t) D.paint.edict ∧
    (p.revise q).Backs (forward g.yaw.toAddMonoidHom t) E.paint.edict ∧
    p.Prints D.paint.edict.st q

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

omit [Fintype σ] in
lemma clearing (l : D.Fits b j) (r : E.Fits b j) (a : Angle D E f g)
    (cover : (m.station U F).TwinCover (x.machine m) (x.machine n).R)
    (v : σ → C.ι → ℚ) (live : ∀ i, C.Live (qr (v i))) (i) :
    Clearing D E f g (wheelhouse I C v i) := by
  have live' : C.ledger.openAt (v i) :=
    C.live_iff.mpr ⟨C.ledger.supports_width _, by rw [Ledger.label_self]; exact live i⟩
  obtain ⟨p,q,t,s,-,u,h⟩ := a.axis l r live'
  refine ⟨_,_,s,?_,?_,t.prints cover _⟩
  · rw [wheelhouse, forward_rate]
    exact u
  · rw [wheelhouse, forward_rate]
    exact h

omit [Serre.Available] in
private theorem tag (θ : σ → ℚ →+ Entry I C.Yaw) (v : σ → ℚ) :
    Atlas.tag 0 (fun i => forward g.yaw.toAddMonoidHom (θ i)) v =
      Entry.relabel g.yaw.toAddMonoidHom (Atlas.tag 0 θ v) := by
  simp [Atlas.tag, map_sum]; rfl

variable [DepositLaw] [Forge.DialLaw]

private theorem pair (l : D.Fits b j) (r : E.Fits b j) (a : Angle D E f g)
    (v : σ → C.ι → ℚ) (live : ∀ i, C.Live (qr (v i))) :
    Nonempty (Parlay D E f g ⟨0,v⟩) := by
  let tl i := forward f.yaw.toAddMonoidHom (wheelhouse I C v i)
  let tr i := forward g.yaw.toAddMonoidHom (wheelhouse I C v i)
  have aug := a.growth.choose_spec
  obtain ⟨_,age⟩ := l.age
  have inc : Hedge.Includes (M := x.machine m) (R := (x.machine n).R)
      (Forge.fence D.paint.bill.edict.toWharf) (Forge.fence E.paint.bill.edict.toWharf) :=
    aug.includes age.stocks age.sound r.age.choose_spec.sound _ _
  choose p q pq using clearing l r a inc.covers v live
  have src : Forge.Factory p D.paint.edict tl :=
    ⟨fun i => (pq i).1,fun i => (pq i).2.1⟩
  have dl : D.paint.edict.Basic := l.served.polished.basic
  have dr : E.paint.edict.Basic := r.served.polished.basic
  obtain ⟨w,wx,wy⟩ := src.pair (q := q) dl (fun i => (pq i).2.2.1)
    (fun i => (pq i).2.2.2.paints inc (fun _ => aug.slots))
  exact ⟨{
    d := Forge.dims p
    left := w.ruler tl
    right := (w.dye (Forge.pastels (x.machine m) (x.machine n).R) q).ruler tr
    src := compass D.paint.head tl
    tgt := compass E.paint.head tr
    src_route := wheelhouse_route v l a.left
    tgt_route := wheelhouse_route v r a.right
    calibrated_left := Forge.DialLaw.calibrated wx dl
    calibrated_right := Forge.DialLaw.calibrated wy dr
    twin := Forge.DialLaw.twin wx dl _ inc.covers
    tags t := ⟨_,tag (wheelhouse I C v) _,tag (wheelhouse I C v) _⟩
  }⟩

omit [Serre.Available] in
theorem law : ParlayLaw where
  pair := pair

end Parlay
/-- One Parlay covers a compactum and all its positive rescalings. -/
theorem Parlay.compact
    [ParlayLaw]
    (l : D.Fits b j) (r : E.Fits b j) (a : Angle D E f g)
    {Z} (k : IsCompact Z) (z : Z ⊆ C.cone.tube) :
    ∃ σ, ∃ _ : Fintype σ, ∃ s : Stencil σ C.ι, Nonempty (Parlay D E f g s) ∧
      (∀ w ∈ (orthant σ).tube, s.Soft C.cone w) ∧
      ∀ x ∈ Z, ∀ t : ℝ, 0 < t → ∃ w, s.Soft C.cone w ∧ s.route w = t • x := by
  classical
  obtain ⟨p,full,pos,c⟩ := Plank.tube_cover k z
  let : Fintype p.Ray := Fintype.ofFinite _
  obtain ⟨pair,soft,cover⟩ := Parlay.in_plank l r a full pos
  exact ⟨_,_,_,pair,soft,fun _ hx => cover _ (c hx)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
