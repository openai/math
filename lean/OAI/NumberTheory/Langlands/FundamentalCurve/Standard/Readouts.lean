module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.CleanBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Stage

/-!
# Pure-stage and compatibility rules for standard and middle stages
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow Filter
open Wires.Frame (Compatible ReaderAmplifies ReaderHasClear)
open scoped Classical Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P}
variable {F : W.Frame d}

omit [W.Laws] in
theorem sent {σ g} (h : F.Clean σ g) (H : F.Sound)
    {s x} (m : x ∈ d.onWord s) : g x ∈ d.onWord (s.image σ) := by
  obtain ⟨w,rfl⟩ := P.exists_word s
  obtain ⟨f,rfl⟩ := H.exists_put w m
  obtain ⟨v,i⟩ := P.exists_word (w.rows.image σ)
  obtain ⟨Y,e,_,_,k⟩ := h w v (fun _ u => i.symm ▸ Finset.mem_image_of_mem σ u)
  rw [k, ← i]; exact H.mem ..

abbrev accept (W : Wires A k) (c : Circles A) (S : Retained) (hard : Prop) :
    _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Allowed W.C :=
  fun {_ _} => Allowed W.score c S hard

namespace SpanData

variable {D : SpanData A d} (H : F.Good D.sc) (S : Retained)
include H

theorem pureBg : F.Pure (D.stage S) 1 (accept W D.circles S False) where
  rat h := h.1
  strict h := Allowed.of_strict h
  seq i j := Allowed.combo W.seq i j
  inj := by
    intro s x y i j e
    funext z
    rw [((D.bg ..).mp i).eq z, ((D.bg ..).mp j).eq z,e]
  image w f := by
    constructor
    · rintro ⟨x,i,e⟩
      exact (Allowed.pres (H.pres w)).mp (e ▸ ((D.bg ..).mp i).ok)
    · intro m
      have k := (Allowed.pres (H.pres w)).mpr m
      have e := D.sc.tr_one k.rat
      exact ⟨fun z => D.sc.tr z (F.put w f), (D.bg ..).mpr
        ⟨e.symm ▸ k,e.symm ▸ H.mem w f,fun z => by rw [e]⟩,e⟩

theorem readerAmplifies :
    ReaderAmplifies (fun _ => F.genericReader) (D.stage S) := by
  rintro σ g ⟨h,c,r⟩ s x hx
  have i := (D.bg ..).mp hx
  have e (z) : h (x z) = g z (x z) :=
    r z (f := fun _ => x z) (fun _ => rfl) 0
  simp only [← e]
  have p := c.pres H
  exact (D.bg ..).mpr
    ⟨(Allowed.pres p).mpr i.ok,sent c H.toSound i.mem,
      fun z => by rw [p.tr _ i.ok.rat, ← i.eq z]⟩

omit [W.Laws] in
theorem readerHasClear :
    ReaderHasClear (fun _ => F.genericReader) (D.stage S) := by
  intro w f c
  have cl := (H.pres w).clear c
  exact ⟨fun _ => F.put w f, (D.bg ..).mpr
    ⟨Allowed.of_clear cl,H.mem ..,fun z => (D.sc.tr_clear z cl).symm⟩,fun _ _ => rfl⟩

end SpanData
namespace StageData

variable {E : Nat.Primes → Type} {D : StageData E A d} (g : D.Good)
    (H : F.Good D.sc) (S : Retained)
include g H

theorem pureBg : F.Pure (D.stage S) (.gen 0) (accept W D.circles S True) where
  rat h := h.1
  strict h := Allowed.of_strict h
  seq i j := Allowed.combo W.seq i j
  inj := by
    intro s x y i j e
    change D.origin S x = D.origin S y at e
    exact ((D.bg ..).mp i).ext (e.symm ▸ (D.bg ..).mp j)
  image w f := by
    constructor
    · rintro ⟨x,i,e⟩
      change D.origin S x = F.put w f at e
      exact (Allowed.pres (H.pres w)).mp (e ▸ ((D.bg ..).mp i).ok)
    · intro m
      obtain ⟨x,i⟩ := g.tracks ((Allowed.pres (H.pres w)).mpr m) (H.mem w f)
      exact ⟨x,i.bg,i.origin⟩

def through (l : Probe E) : F.Reader (D.scope.lens l).model where
  rep := Lens.Reads _
  unique i j := i.unique j
  scalar := Lens.Reads.scalar
  add := Lens.Reads.add
  mul := Lens.Reads.mul
  move := Lens.Reads.move
  bound h := h.choose.2
  word := ⟨by rintro ⟨f,m,rfl⟩; exact ⟨_,⟨_,rfl⟩,m⟩,by rintro ⟨_,h,m⟩; exact h.supp m⟩
  clear w x c := by
    let L := D.scope.lens l
    have k := (H.pres w).clear c
    have safe : L.Safe (fun _ => F.put w x) := by
      refine ⟨0, le_rfl, Eventually.of_forall fun n => ?_⟩
      rw [zero_mul]
      apply g.pole (l.point n) k.rat le_rfl
      simpa using (k.strictAt (D.center (l.point n))).ok
    exact ⟨_, ⟨⟨safe,w.rows,fun _ => H.mem ..⟩,rfl⟩⟩

/-- The reader on each pose. -/
def reader : (a : Kept E S) → F.Reader (D.scope.models S a)
  | ⟨⟨.gen,_⟩,_⟩ => F.genericReader
  | ⟨⟨.low l,_⟩,_⟩ | ⟨⟨.high l,_⟩,_⟩ => through g H l

theorem readerAmplifies :
    ReaderAmplifies (reader g H S) (D.stage S) := by
  rintro σ q ⟨h,c,k⟩ s x hx
  have i := (D.bg ..).mp hx
  have p := c.pres H
  refine Tracks.bg
    ⟨(Allowed.pres p).mpr i.ok,sent c H.toSound i.mem, fun a r => ?_⟩
  have e : D.profile (h (D.origin S x)) = fun t => h (D.profile (D.origin S x) t) :=
    funext fun t => p.tr _ i.ok.rat
  rw [e]
  have n := i.reads a r
  specialize k a
  rcases a with ⟨⟨(_|l|l),t⟩,_⟩
  · exact (k (f := fun _ => D.profile (D.origin S x) t) (fun _ => n.symm) 0).symm
  · exact k n
  · exact k n
omit [W.Laws] in
theorem readerHasClear :
    ReaderHasClear (reader g H S) (D.stage S) := by
  intro w f c
  have cl := (H.pres w).clear c
  obtain ⟨x,i⟩ := g.tracks (S := S) (Allowed.of_clear cl) (H.mem w f)
  refine ⟨x,i.bg,fun a => ?_⟩
  have n := i.reads a (Classical.ofNonempty)
  have e : D.profile (F.put w f) = fun _ => F.put w f :=
    funext fun _ => D.sc.tr_clear _ cl
  rw [e] at n
  rcases a with ⟨⟨(_|l|l),t⟩,_⟩
  · exact fun _ => n.symm
  · exact n
  · exact n

end StageData
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
