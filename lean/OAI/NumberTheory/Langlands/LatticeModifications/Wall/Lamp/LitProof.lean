module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomePost
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI

/-!
# Annual posts are lit when cells are ready.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp

open _root_.CategoryTheory AG Ordnance Lab Mint WT

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {E : A.Edition σ}

lemma patrol (R : Roster) (a t) : Plaques.Patrol (R.keystone t) (R.border a) where
  sub := R.keystone_border a t
  stable {i} hi {j} hj {k} hk := by
    rw [←inv_inv (i*j*k), mul_inv_rev]
    exact R.inv_border a (R.mul_border a ((R.keystone t).inv_mem hk)
      (R.inv_border a (R.mul_border a hi hj)))

lemma antitone (R : Roster) : Antitone R.keystone :=
  fun _ _ h _ hu i hi => J.congruence_anti h (hu i hi)

variable [Subsingleton R.I] [GlowAPI R] [ScanAPI R] [PlateauAPI R] [BlinkLaw R]
  {a : ℕ} {i : R.I} {α : Type} [Finite α]
  (b : A.Body)

namespace Street

lemma post_valid [R.Valid] [Finite σ]
    (b : A.Body) (v : E.Valid) {q : Eon} {h : q.Valid S a} {N : Node R.k}
    {z : Street E (h.reed i α) N} (r : z.Ready) :
    z.post.Valid E.chart where
  soon := r.soon b
  healthy x := v.healthy b (r.ok x)
  co := R.isCO_keystone _
  patrol := Lamp.patrol ..
  compact := R.compact_border _
  pitch _ hj j := (hj j).2
  blank _ _ _ hx hy e nx := by
    have eq := GlowAPI.blank h i hx.clear hy.clear nx (e.symm ▸ nx)
    simp only [post, eq, true_and]
  unique _ _ _ := E.ticket_unique b r.reed
  activate u {x} _ := by
    obtain ⟨_,_,t⟩ := b.activate (h.light i x) (z.val u) r.reed
    obtain ⟨_,l,e⟩ := Edition.walk b v (r.ok u) t
    exact ⟨_,_,l,e.symm ▸ Edition.ticket_reserve b v (r.ok u) t⟩

omit [Subsingleton R.I] [GlowAPI R] [Finite α] in
include b in
lemma post_hears
    {a' q r} {h : Eon.Valid q S a} {h' : Eon.Valid r S a'}
    {N N' : Node R.k} {τ β : Type} [Finite β] {F : A.Edition τ}
    (z : Street E (h.reed i α) N) (z' : Street F (h'.reed i β) N')
    {u v} {f : (h'.reed i β).Map (h.reed i α)}
    {t : A.D.Dye α → A.D.Dye β → Prop}
    (hf : ∀ ⦃x y⦄, h.Clear x → h'.Clear y → t x y →
      f.Reads (h'.light i y) (h.light i x))
    {m : (z.val u).Arrow (z'.val v)} (track : m.Tracks f) (g) :
    z.post.Hears z'.post u v Eq t (E.token F g m) ∧
    z.post.Books z'.post u v t (E.token F g m) := by
  constructor
  · rintro _ _ hx hy e _ _ hc _ rfl D
    exact track.view b (h'.reed_valid i β) hc (hf hx.clear hy.clear e) D
  · intro _ _ hx hy e
    exact E.ticket_pass F g track (hf hx.clear hy.clear e)

end Street

namespace Annual

variable {l : ℕ} {T : Node.Tower R.k (Years S a l)}
  (C : Annual E i α T)

include b

private lemma reads {x y} {u : C.city.cells x} {v : C.city.cells y}
    (m : C.city.Move u v) :
    let t := fun w z : A.D.Dye α => z.Reads 1 0 some w (C.lit.U x)
    (C.lit.post x).Hears (C.lit.post y) u v Eq t m.ref.toMap ∧
    (C.lit.post x).Books (C.lit.post y) u v t m.ref.toMap := by
  obtain ⟨_,e,m,track,rfl⟩ := m
  exact Street.post_hears b (C.z x) (C.z y)
    (fun _ _ hw hz g => down_reads _ _ e i hw hz g)
    track LinearMap.id

lemma lit_valid [R.Valid] [Finite σ] (v : E.Valid) (r : C.cabinet.Ready) :
    C.lit.Valid E.chart where
  post y := Street.post_valid b v (r.ready y)
  anti := fun _ _ e => antitone R (show _ from e.1)
  hears m := (reads b C m).1
  books m := (reads b C m).2

end Annual
end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
