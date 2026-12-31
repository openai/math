module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SplitProof
import OAI.NumberTheory.Langlands.AcBasic

/-! # Additive structure of endpoint witnesses -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

open Filter Classical Matrix
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D : Row Wires}

lemma Link.seq {I J L : Type} [Fintype I] [Fintype J]
    {x : Sheet Space (I → K)} {y : Sheet Space (J → K)} {z : Sheet Space (L → K)}
    {M : Matrix J I K} {N : Matrix L J K} {s} {p : Price Space K} {c d}
    (h : Link p s x M y c) (k : Link p s y N z d) :
    Link p s x (N*M) z (c+d) := by
  rw [Link,send_mul]
  exact (h.weak.map (Matrix.mulVecLin N)).trans k

namespace Thermal.Scenario

variable {x : T.Raw A} {y : T.Raw B} {z : T.Raw D}
variable {f : Mor A.obj B.obj} {g : Mor B.obj D.obj} {a : T.Scenario}

set_option backward.isDefEq.respectTransparency.types false in
lemma Wit.seq (h : a.Wit x f y) (k : a.Wit y g z) : a.Wit x (f ≫ₐ g) z := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  refine ⟨fun i => c i + d i, by simpa using hc.add hd, ?_⟩
  filter_upwards [h,k,over_seq K f g] with i hi ki e
  rw [Pair,e,mul_add,transpose_mul]
  refine ⟨hi.1.seq ki.1, ?_⟩
  rw [add_comm]
  exact ki.2.seq hi.2

variable [SheetAPI]

lemma Wit.neg (w : a.Wit x f y) (hx : x.Supported) : a.Wit x (-f) y := by
  let e := a.one_mul x
  have wi := (a.origin (A := 1) (B := 1) (-aid _)).mul_left hx
  have g (m : Mor (Row.obj (1 : Row Wires)) (Row.obj (1 : Row Wires))) :
      (-m) ⊗ₐ aid A.obj = -(m ⊗ₐ aid A.obj) :=
    map_neg (AddMonoidHom.mk' (· ⊗ₐ aid A.obj) (fun _ _ => add_tMap ..)) m
  rw [g,tMap_aid] at wi
  change a.Wit _ (-aid (Row.obj (1 * A))) _ at wi
  simpa using e.2.seq (wi.seq (e.1.seq w))

variable [ClearAPI]

lemma Wit.add {g : Mor A.obj B.obj} (v : a.Wit x f y) (w : a.Wit x g y)
    (h : A.Same B) (hx : x.Supported) (hy : y.Supported) :
    a.Wit x (f+g) y := by
  let d := a.diag (ClearAPI.clear a) hx
  let c := a.codiag (ClearAPI.clear a) hy
  simpa [Mor.seq_add, Mor.add_seq] using ((d.seq (v.sum_left hx .rfl h.symm)).seq
    (w.sum_right hx hy hy h.symm .rfl)).seq c

lemma wit_thin (f : Mor A.obj B.obj)
    (h : A.Same B) (hx : x.Supported) (hy : y.Supported)
    (atom : ∀ g : Mor A.obj B.obj, (∀ᶠ n in u.f, Partial (g.wireMat n)) → a.Wit x g y) :
    a.Wit x f y := by
  suffices hh : ∀ F : Col.Fam A.obj B.obj, Col.Thin F →
      ∃ f : Mor A.obj B.obj, f.Writes F ∧ a.Wit x f y by
    obtain ⟨_,hw,w⟩ := hh _ (Mor.Writes.rep f).thin
    exact hw.eq_of (.rep f) (fun _ => rfl) ▸ w
  intro F hF
  induction hF with
  | atom hf =>
    have hw := writes_ofThin _ _ _ (.atom hf)
    refine ⟨_,hw,atom _ ?_⟩
    filter_upwards [hf,hw.wireMat_eq] with n hn e using e.symm ▸ hn
  | add _ _ i j =>
    obtain ⟨_,hw,w⟩ := i
    obtain ⟨_,hv,v⟩ := j
    exact ⟨_, hw.add hv, w.add v h hx hy⟩
  | neg _ i =>
    obtain ⟨_,hw,w⟩ := i
    exact ⟨_,hw.neg,w.neg hx⟩
  | congr _ eq i =>
    obtain ⟨_,hw,w⟩ := i
    exact ⟨_,hw.congr eq,w⟩

lemma wi_bip (h : A.Same B) (u : T.Raw h.sum)
    (hx : x.Supported) (hy : y.Supported) (hu : u.Supported)
    (il : a.Wit x bip.inl u) (ir : a.Wit y bip.inr u)
    (ol : a.Wit u bip.fst x) (or' : a.Wit u bip.snd y) :
    a.Wi u (.refl _) (x.sum h y) := by
  have hs := hx.sum hy h
  constructor
  · have l := ol.seq (a.inl hx hy h)
    have r := or'.seq (a.inr hx hy h)
    have w := l.add r .rfl hu hs
    rw [bip.total] at w
    exact w
  · have l := (a.fst hx hy h).seq il
    have r := (a.snd hx hy h).seq ir
    have w := l.add r .rfl hs hu
    rw [bip.total] at w
    exact w

end Thermal.Scenario

lemma Model.pt_act_of_wi [ThreadAPI] (M : Model T)
    {x : T.Raw A} {y : T.Raw B} (hx : x.Good) (hy : y.Good)
    (e : A.Iso B) (h : ∀ a : T.Scenario, a.Wi x e y) :
    M.sys.act e (M.pt x) = M.pt y := by
  rw [← M.pt_act hx e]
  apply M.pt_eq_of_wi (hx.act e) hy
  intro a
  have u := a.wi_act x e
  have l := u.2.seq (h a).1
  have r := (h a).2.seq u.1
  simp at l r
  exact ⟨l,r⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
