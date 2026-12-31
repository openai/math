module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Wing.Boarding
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Manifesto

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open AG Mint Lamp Ordnance Setting Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {X Y : Node R.k}
    {P : Post (A.usingLabels B.D) σ Unit X} {Q : Post B τ Unit Y}
    {a : (A.usingLabels B.D).ChartBook σ} {b : B.ChartBook τ}
    {f : Chord (A.usingLabels B.D) σ B τ}

def Post.Pass.Flagged {s p i k} (l : Post.Pass A P Q f s p i k)
    (r : Freight a b f) :=
  ∀ ⦃x y⦄, P.Ok x → Q.Ok y → y.Reads 1 s some x P.U →
    ∀ {L H} {v : a.shelf.Active L} {w : b.shelf.Active H}
      (j : Freighter f v w), r.ships j →
      ∀ {u z}, (P.book i x).atRig L u → (Q.book k y).atRig H z →
        z.comp l.map.fee = j.map.fee.comp u


lemma Post.Valid.booked (h : Q.Valid b) (sb : b.Scaffold)
    (k : Q.cells) {y} (ok : Q.Ok y) :
    ∀ᶠ H : B.Rig in atTop, ∃ z, (Q.book k y).atRig H z := by
  obtain ⟨H₀,_,_,r⟩ := h.activate k ok
  obtain ⟨g⟩ := r.pass True.intro
  filter_upwards [eventually_ge_atTop H₀,sb.active] with H le _
  obtain ⟨i⟩ := le
  exact ⟨_,g ⟨i,rfl⟩⟩

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {d : Dial S σ}
    {i : R.I} {n : ℕ}
    {w : Wing A d i Q b f n}
    {r : Freight ((A.usingLabels B.D).alcove d) b f}

namespace Wing

variable {j : ℕ} {e : (S.profile i).Aux → ℕ} {x : Input S i n}
    {u : Plan (A.usingLabels B.D) d i j e x}

def Boarding (w : Wing A d i Q b f n)
    (r : Freight ((A.usingLabels B.D).alcove d) b f) :=
  ∀ v, ∀ᶠ k in Q.soon, ∃ t : w.passes v k, t.Flagged r

lemma Boarding.flagged [Subsingleton R.I] [HomeAPI R]
    (a0 : (A.usingLabels B.D).WTReady) (d0 : d.Valid)
    (b : w.Boarding r)
    (h : u.year ≤ w.year) :
    ∃ t : w.Pass u, t.inward.Flagged r := by
  have := (w.valid w.year).soon
  have := w.admitted.soon
  obtain ⟨via,⟨s⟩⟩ := ((u.advance a0 d0 h).pass u.cell).exists
  obtain ⟨cell,t,g⟩ := (b via).exists
  exact ⟨⟨h,via,cell,s,u.advance a0 d0 h,t⟩,g⟩

variable [CarryAPI R.toGround] [ReelLegible R]
    (sa : ((A.usingLabels B.D).alcove d).Scaffold)
    {p : w.Pass u}
    (hp : p.inward.Flagged r)
include sa hp

lemma Pass.flag
    {z : B.D.CoinProbe} (h : w.tests u z) (δ δ' : ℤ) (eδ : δ + w.shift = δ') :
    ∀ᶠ L : (A.usingLabels B.D).Rig in atTop,
      ∀ {v : ((A.usingLabels B.D).alcove d).shelf.Active L}
        {H} {t : b.shelf.Active H}
        (j : Freighter f v t), r.ships j →
      ∀ {α β}, (u.offer.test δ z.plaque).book.atRig L α →
        (p.place.offer.test δ' z.plaque).book.atRig H β →
        β.comp p.lift.map.fee = j.map.fee.comp α := by
  subst δ'
  have ok := (w.valid u.year).ok (x := z) h.1 δ
  have via := (w.valid w.year).ok h.2.1 δ
  have last := w.admitted.ok h.2.2 (δ+w.shift)
  filter_upwards [(w.valid w.year).booked sa p.via via] with L fee v H t g k α β hα hβ

  obtain ⟨γ,m⟩ := fee
  have read := reads_flood δ 0 p.door.le z.plaque
  rw [add_zero] at read
  obtain ⟨k₀⟩ := p.step.books True.intro ok via read
  have e := (w.valid u.year).unique u.cell ok (k₀ m) hα
  have eq := hp via last (reads_flood δ _ w.door.le z.plaque) g k m hβ
  exact (congrArg (fun q => LinearMap.comp q p.step.map.fee) eq).trans
    (congrArg g.map.fee.comp e)

lemma Pass.marks
    {P : B.D.Batch} {K : Finset ℤ}
    (q : ∀ i, w.tests u ⟨P.V i,P.plaque i⟩) (s : ℤ)
    (k : P.I × K) :
    ∀ᶠ L : (A.usingLabels B.D).Rig in atTop,
      ∀ {v : ((A.usingLabels B.D).alcove d).shelf.Active L}
        {H} {t : b.shelf.Active H} (j : Freighter f v t), r.ships j →
        ∀ (a : u.offer.House P K (s-w.shift) ((A.usingLabels B.D).alcove d) v)
          (d : p.place.offer.House P K s b t),
          j.after (a k).leg = (p.lift.serve q d k).leg := by
  filter_upwards [Pass.flag sa hp (q k.1) (k.2 + (s-w.shift)) (k.2+s)
    (by rw [add_assoc, sub_add_cancel])] with L g v H t j hj a d
  have e := g j hj (Dock.booked True.intro (a k)) (Dock.booked True.intro (d k))
  suffices ∀ (x y : (u.offer.request P K (s-w.shift) k).val.Leg (b.quote H t) f.call f.width),
      x.map.fee = y.map.fee → x = y from this _ _ e.symm
  intro x y h
  have h' := Counter.Map.ext (x.base.trans y.base.symm) h
  cases x; cases y; cases h'; rfl

end Wing
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
