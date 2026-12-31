module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Raise
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Echo

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Seen

variable {D E : DGCat.{0}}

section
variable {C : Type} [Category C] {x y z w : C}

lemma prepend (i : x ≅ y) {f : y ⟶ z}
    (b : Function.Bijective (fun u : z ⟶ w => f ≫ u)) :
    Function.Bijective (fun u : z ⟶ w => (i.hom ≫ f) ≫ u) := by
  refine ⟨fun _ _ e => b.1 (by simpa using e), fun v => ?_⟩
  obtain ⟨u,a⟩ := b.2 (i.inv ≫ v)
  exact ⟨u,by simp [a]⟩

lemma append_iso (i : y ≅ z) {f : x ⟶ y}
    (b : Function.Bijective (fun u : w ⟶ x => u ≫ f)) :
    Function.Bijective (fun u : w ⟶ x => u ≫ f ≫ i.hom) := by
  refine ⟨fun _ _ e => b.1 ((cancel_mono i.hom).mp (by simpa using e)), fun v => ?_⟩
  obtain ⟨u,a⟩ := b.2 (v ≫ i.inv)
  exact ⟨u,by dsimp at a ⊢; rw [← Category.assoc,a]; simp⟩

end

lemma up_pre {x y z : Diag seq E} (i : x ≅ y) {f : y ⟶ z} (h : seq.IsColim f) :
    seq.IsColim (i.hom ≫ f) :=
  ⟨h.isConst, fun w b => prepend i (h.universal w b)⟩

lemma down_post {x y z : Diag twr E} (i : y ≅ z) {f : x ⟶ y} (h : twr.IsLim f) :
    twr.IsLim (f ≫ i.hom) :=
  ⟨h.isConst, fun w b => append_iso i (h.universal w b)⟩

variable [Stable D] [Stable E] {p : Enh D E}

lemma source_up {x y : Diag seq E} {u : x ⟶ y}
    (h : ∀ a, Nonempty (p.comp a ≅ x) → Seal.SeesUp p a)
    (w : seq.IsColim u) : Source (p.post seq).h u := by
  intro a i
  obtain ⟨b,_,f,_,t,c,n⟩ := h a ⟨i⟩
  have k : seq.IsColim ((p.post seq).h.map f) :=
    (seq.isColim_iff ((p.post seq).exact t)).mpr ⟨c.comp p,n⟩
  exact ⟨b,f,k.uniq (up_pre i w)⟩

lemma target_down {x y : Diag twr E} {u : x ⟶ y}
    (h : ∀ b, Nonempty (p.comp b ≅ y) → Seal.SeesDown p b)
    (w : twr.IsLim u) : Target (p.post twr).h u := by
  intro b j
  obtain ⟨a,_,f,_,t,c,n⟩ := h b ⟨j⟩
  have k : twr.IsLim ((p.post twr).h.map f) :=
    (twr.isLim_iff' ((p.post twr).exact t)).mpr ⟨c.comp p,n⟩
  obtain ⟨i,e⟩ := (down_post j k).uniq w
  exact ⟨a,f,i,e.symm⟩

end Seen

section TileRaise

variable {B : SealBase} {s : Seal B} {m : Seal.Mode}
  {D E : DGCat.{0}} {p : Enh D E} {F : Enh s.S E}
  (c : ∀ i, m.Complete (s.price i)) (k : s.Ready m p F)

include k

lemma cuts_target {i t} {x : Diag arrow s.S} (h : Cut (s.price i) t x) :
    Target p.h (F.comp x).arr := by
  rw [arr_comp]
  obtain ⟨a,_,_,u,b⟩ := h
  exact k.cuts i _ _ u a b

variable [Stable D] [Stable E]

include c

lemma up_source (a : m.up) {i} {x : Diag arrow (seq ⤇ s.S)} (h : Up (s.price i) x) :
    Source (p.post seq).h ((F.post seq).comp x).arr :=
  source_up (k.up a i _ h.1) (send_up c k.echo a h)

lemma down_target (a : m.down) {i} {x : Diag arrow (twr ⤇ s.S)} (h : Down (s.price i) x) :
    Target (p.post twr).h ((F.post twr).comp x).arr :=
  target_down (k.down a i _ h.1) (send_down c k.echo a h)

lemma tile_raise (r : Model p) (t : Tile B.I m)
    (x : Diag t.cell s.S) (h : Allow s.price t x) :
    Raise r.q t.incl (F.comp x) := by
  cases t with
  | mark => exact r.marks k.conservative Invert.marks _
  | cut => exact r.target (cuts_target k h)
  | up a =>
    obtain ⟨_,h⟩ := h
    refine r.tip_source (G := seqGraph) k.conservative ?_
    rw [Tip.read_comp]
    exact up_source c k a h
  | down a =>
    obtain ⟨_,h⟩ := h
    refine r.tip_target (G := twrGraph) k.conservative ?_
    rw [Tip.read_comp]
    exact down_target c k a h

end TileRaise

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
