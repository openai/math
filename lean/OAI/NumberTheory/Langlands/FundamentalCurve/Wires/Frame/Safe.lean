module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Pure.Cancel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Swap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.State

/-!
# Safe replay at one word
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {M : Type} {m : M → Model k P}

namespace Wires.Frame

variable {B : Stage m} {a : M} {F : W.Frame (m a)} {ok : Allowed W.C}

private theorem goodAt_avoiding {i : P.I} {b : M} {t u : Finset P.I} {y}
    {token : Token m} (hi : i ∈ t) (hy : y ∈ (m b).onWord t)
    (hd : Disjoint t u)
    (h : ∀ s x, token.seed i b s x → OnlyAt i s t → Disjoint s u → Commute x y) :
    token.GoodAt i b t y := by
  obtain ⟨q,hq⟩ := Place.exists_avoiding P.wire P.wire P.aleph0_le P.size
    (fun t => (P.fiber t).ge) (t ∪ u : Finset _)
    (Pool.finite_small _)
  let inc : Place (fun j : (t : Set P.I) => P.wire j) P.wire :=
    ⟨⟨Subtype.val,Subtype.val_injective⟩, fun _ => rfl⟩
  obtain ⟨p,hp,hp'⟩ := Place.extend_of_disjoint inc q (by
    intro j k h; change j.1 = q k at h
    exact hq k (h ▸ Finset.mem_union_left u j.2))
  have fix j (hj : j ∈ t) : p j = j := hp ⟨j,hj⟩
  have ft : t.map p.emb = t :=
    (Place.map_congr (q := 1) _ fix).trans (Place.map_one _)
  have fy : (m b).move p y = y :=
    ((m b).move_congr (q := 1) hy fix).trans ((m b).move_one _)
  have avoids j : p j ∉ u := by
    by_cases hj : j ∈ t
    · rw [fix j hj]
      exact Finset.disjoint_left.mp hd hj
    · rw [hp' j hj]
      exact fun h => hq j (Finset.mem_union_right t h)
  intro s x hx ho
  apply (m b).move_injective p
  rw [map_mul, map_mul, fy]
  have hx' := token.move p hx
  have ho' := ho.map p.emb
  rw [fix i hi] at hx'
  rw [ft, Place.emb_apply, fix i hi] at ho'
  apply h _ _ hx' ho'
  rw [Finset.disjoint_left]
  intro j hj
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
  exact avoids k

variable [W.Laws]
variable (hp : F.Pure B a ok) (hint : W.ClearRoom)
    (hF : F.Sound) (rot : F.Rotates)
    {u z t : P.Word} (hu : Disjoint u.rows t.rows) (hz : Disjoint z.rows t.rows)
    (huz : Disjoint u.rows z.rows) (hY : 0 < W.size z.obj)
    (c : Corner u.obj z.obj) (hc : c.Valid (fun _ _ => W.score.Strict))

include hp hint hF rot huz hY hc

/-- At other models, an operator commuting with the input and missing
the rows involved in the corner still commutes with the compressed operator. -/
private theorem commute_replay
    {x y} (hx : x ∈ B.bg (u.rows ∪ t.rows)) (hy : y ∈ B.bg (z.rows ∪ t.rows))
    {f : Mor (u.obj ⊗ₒ t.obj) (u.obj ⊗ₒ t.obj)}
    (ex : x a = F.put (u.pair t hu) f)
    (ey : y a = F.put (z.pair t hz) ((c.pad t.obj).read f))
    {b : M} {s : Finset P.I} {g} (hg : g ∈ (m b).onWord s)
    (su : Disjoint s u.rows) (sz : Disjoint s z.rows)
    (h : Commute g (x b)) : Commute g (y b) := by
  have bra := W.clear_tBraid u.obj z.obj
  obtain ⟨e,he,ee⟩ := (hp.image u c.e).mpr (hp.strict (hc.p.seq hc.i))
  obtain ⟨l,hl,el⟩ := (hp.image (u.pair z huz) _).mpr
    (hp.strict (bra.strict.seq (hc.i.tensor hc.p)))
  obtain ⟨r,hr,er⟩ := (hp.image (u.pair z huz) _).mpr
    (hp.strict ((hc.p.tensor hc.i).seq (W.clear_inv bra).strict))
  rw [Pool.Word.rows_pair] at hl hr
  have eq : e * y = l * x * r := by
    let v := u.rows ∪ z.rows ∪ t.rows
    have uy : z.rows ∪ t.rows ⊆ v := Finset.union_subset_union
      Finset.subset_union_right le_rfl
    have ux : u.rows ∪ t.rows ⊆ v := Finset.union_subset_union
      Finset.subset_union_left le_rfl
    have sub : u.rows ∪ z.rows ⊆ v := Finset.subset_union_left
    apply hp.inj
      ((B.bg v).mul_mem (B.mono (Finset.subset_union_left.trans sub) he) (B.mono uy hy))
      ((B.bg v).mul_mem ((B.bg v).mul_mem (B.mono sub hl) (B.mono ux hx)) (B.mono sub hr))
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ee, ey, el, er, ex,
      rot.swap_eq hF u z t hu hz huz]
  have hcom : Commute g (e b * y b) := by
    rw [← Pi.mul_apply, eq, Pi.mul_apply, Pi.mul_apply]
    have dis := Finset.disjoint_union_right.mpr ⟨su,sz⟩
    exact (((m b).commute hg (B.valid hl b) dis).mul_right h).mul_right
      ((m b).commute hg (B.valid hr b) dis)
  have eg := (m b).commute hg (B.valid he b) su
  let q := s ∪ (z.rows ∪ t.rows)
  have gq : g ∈ (m b).onWord q := (m b).mono Finset.subset_union_left hg
  have yq : y b ∈ (m b).onWord q := (m b).mono Finset.subset_union_right (B.valid hy b)
  have commutator := ((m b).onWord q).sub_mem
    (((m b).onWord q).mul_mem gq yq) (((m b).onWord q).mul_mem yq gq)
  apply sub_eq_zero.mp
  refine hp.cancel hint hF u hY c hc he ee commutator
    (Finset.disjoint_union_left.mpr ⟨su,Finset.disjoint_union_left.mpr ⟨huz.symm, hu.symm⟩⟩) ?_
  rw [mul_sub, ← mul_assoc, ← eg.eq, mul_assoc, hcom.eq, mul_assoc, sub_self]

/-- Replay to a safe operator. -/
theorem Pure.safe
    (blank : ∀ i ∈ z.rows, ∀ b s x, ¬ (B.color i).seed i b s x)
    {x} (hx : B.Safe (u.rows ∪ t.rows) x)
    {f : Mor (u.obj ⊗ₒ t.obj) (u.obj ⊗ₒ t.obj)}
    (ex : x a = F.put (u.pair t hu) f) :
    ∃ y, B.Safe (z.rows ∪ t.rows) y ∧
      y a = F.put (z.pair t hz) ((c.pad t.obj).read f) := by
  have hf := (hp.image (u.pair t hu) f).mp
    ⟨x, by rw [Pool.Word.rows_pair]; exact hx.bg, ex⟩
  have id := (W.clear_aid t.obj).strict
  obtain ⟨y,hy,ey⟩ := (hp.image (z.pair t hz) ((c.pad t.obj).read f)).mpr
    (hp.seq (hp.strict (hc.i.tensor id)) (hp.seq hf (hp.strict (hc.p.tensor id))))
  rw [Pool.Word.rows_pair] at hy
  refine ⟨y, ⟨hy, ?_⟩, ey⟩
  intro b i hi
  refine goodAt_avoiding hi (B.valid hy b)
    (Finset.disjoint_union_left.mpr ⟨huz.symm, hu.symm⟩) ?_
  intro s g hg ho su
  have iz : i ∉ z.rows := fun h => blank i h _ _ _ hg
  have it : i ∈ t.rows := (Finset.mem_union.mp hi).resolve_left iz
  have sz : Disjoint s z.rows := Finset.disjoint_left.mpr fun j js jz =>
    iz ((ho _ js (Finset.mem_union_left _ jz)) ▸ jz)
  apply commute_replay hp hint hF rot hu hz huz hY c hc hx.bg hy ex ey
    ((B.color i).valid hg).2.2 su sz
  apply hx.goodAt b i (Finset.mem_union_right _ it) _ _ hg
  intro j js hu
  have jt := (Finset.mem_union.mp hu).resolve_left (Finset.disjoint_left.mp su js)
  exact ho _ js (Finset.mem_union_right _ jt)
