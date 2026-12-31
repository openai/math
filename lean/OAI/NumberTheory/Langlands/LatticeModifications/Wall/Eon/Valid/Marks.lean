module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Link

/-!
# Badge-linked sectors across palette maps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Set MulOpposite Plaques

namespace Eon.Valid

variable {R : Roster} {D : Setting R} {S T : Shape R} {a b : ℕ} {q r : Eon}
  {h : q.Valid S a} {h' : r.Valid T b}
  {i : R.I} {α β : Type}
  {A : R.Alg} [PerfectRing A R.p]

/-- Scribes agree on which pieces are picked at a badge test. -/
def Marks (h : q.Valid S a) (i : R.I)
    (x : D.Dye α) (p : (h.reed i α).Y A)
    (B : Badge S A) (d : D.Stone) (t : PrimeSpectrum A) : Prop :=
  ∀ z c, palette.Picked p z c ↔
    ∃ k : R.JAll, h.Named i (k • B) z ∧
      (k • B).sector i t = x.mass ∧
      op k⁻¹ • d ∈ x.hit c

variable {x : D.Dye α} {y : D.Dye β}
  {B : Badge S A} {B' : Badge T A}
  {p : (h.reed i α).Y A} {p' : (h'.reed i β).Y A}
  {t : PrimeSpectrum A} {d : D.Stone}

lemma Marks.iff {s} (hp : h.Marks i x p B d t) (hs : h.Marks i x s B d t) (z c) :
    palette.Picked p z c ↔ palette.Picked s z c :=
  (hp z c).trans (hs z c).symm

lemma Shines.marks {s : Scan D (h.reed i α)} (hs : h.Shines i x s) (hA : IsField A)
    (surj : ∀ z, B.low _ = (h.project i).app z → ∃ k : R.JAll, h.Named i (k • B) z) :
    h.Marks i x (s.pick B.inspector d) B d t := by
  intro z c
  have key (k : R.JAll) (e : h.Named i (k • B) z) :
      palette.Picked (s.pick B.inspector d) z c ↔
        (k • B).sector i t = x.mass ∧ op k⁻¹ • d ∈ x.hit c := by
    rw [←hs hA (k • B) z e _ c t, B.smul_inspector, s.shift, op_inv, smul_inv_smul]
  constructor
  · intro g
    obtain ⟨k,e⟩ := surj z ((s.base B.inspector d).symm.trans g.over)
    exact ⟨k,e,(key k e).mp g⟩
  · rintro ⟨k,e,g⟩
    exact (key k e).mpr g

variable [Subsingleton R.I] [R.Valid] [S.EchoLaw] [Nontrivial A] [Finite β]

lemma Link.marks
    {j : R.JAll} {g : β → Option α} {m : ℤ}
    (l : h.Link h' i j g p p' B B')
    (read : y.Reads j m g x (R.keystone q.t))
    (sec : ∀ k : R.JAll,
      ((j*k) • B').sector i t = (k • B).sector i t + m)
    (hp : h'.Marks i y p' B' d t) : h.Marks i x p B d t := by
  obtain ⟨L,hn,hl⟩ := l
  intro z c
  rw [hl, read.hit (R.isCO_keystone _).isCompact]
  constructor
  · rintro ⟨w,e,hc,rw',pic⟩
    obtain ⟨k,hw,hsec,hk⟩ := (hp w e).mp pic
    obtain ⟨k,rfl⟩ : ∃ u, j * u = k := ⟨_,mul_inv_cancel_left j k⟩
    refine ⟨k,(hn ..).mpr ⟨w,rw',hw⟩,?_,subset_flood _ _ ?_⟩
    · rw [sec,read.mass,add_left_inj] at hsec
      exact hsec
    · rw [mem_preimage]
      exact mem_iUnion₂.mpr ⟨e,hc,by rwa [mul_inv_rev, op_mul, mul_smul] at hk⟩
  · rintro ⟨k,hz,hsec,u,hu,hue⟩
    rw [mem_preimage] at hue
    obtain ⟨e,hc,hit⟩ := mem_iUnion₂.mp hue
    have hz' : h.Named i ((u⁻¹ * k) • B) z := by
      rw [mul_smul]
      exact hz.keystone ((R.keystone _).inv_mem hu)
    obtain ⟨w,rw',hw⟩ := (hn ..).mp hz'
    refine ⟨w,e,hc,rw',(hp ..).mpr ⟨_,hw,?_,?_⟩⟩
    · rw [sec, ←hz'.sector, hz.sector, hsec, read.mass]
    · rw [mul_inv_rev,mul_inv_rev,inv_inv,op_mul,op_mul,mul_smul,mul_smul]
      exact hit

end Eon.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
