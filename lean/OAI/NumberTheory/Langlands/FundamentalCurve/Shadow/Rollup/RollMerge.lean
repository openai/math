module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.RollCache
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ShadowFold

/-!
# Packing folds from collapse systems

The input hypothesis `supply` to `merges` provides collapses whose total
actions preserve background and meet a given policy. Choose sockets
with matching cache (bounds use pool size). This constructs folds and
gives the two claims of packing by choosing stocks.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open Cardinal
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W}
variable {M : Type} {m : M → Model k P}

variable {I : Set P.I} {w : W} {B : Stage m}

/-- Desired property of folds expressed on the row map and model actions. -/
abbrev Policy (m : M → Model k P) :=
  (P.I → P.I) → ((a : M) → (m a).R →ₐ[k] (m a).R) → Prop

@[expose] def Handles (B : Stage m) (ok : Policy m) (c : System m I w) : Prop :=
  ∀ (j : Socket I w) (p : B.Rows) (hp : ∀ i, B.rowMove p i ≠ j.row),
    ok (j.hit ∘ B.rowMove p) (fun a => (c a).total j (B.rowMove p) hp) ∧
    ∀ ⦃s x⦄, x ∈ B.bg s →
      (fun a => (c a).total j (B.rowMove p) hp (x a)) ∈ B.bg (s.image (j.hit ∘ B.rowMove p))

private theorem merge {c : System m I w} {ok : Policy m}
    (h : Handles B ok c) (small : #I < P.κ)
    {J : Set P.I} (hj : #J < P.κ) (dis : Disjoint I J) (S : Stock B I) :
    ∃ (f : B.Fold) (i : P.I), ok f.row f.atModel ∧ f.Merge I J i ∧
      (∀ ⦃s x⦄, B.Safe s x → (∀ a, S.Agrees a (x a)) →
        B.Safe (s.image f.row) (f.total x)) ∧
      (∀ ⦃s x⦄, x ∈ B.bg s → ↑s ⊆ I → (∀ a, S.mem a s (x a)) →
        B.Obs (s.image f.row) (f.total x)) := by
  obtain ⟨j,mt,fresh⟩ := c.exists_socket S small hj
  obtain ⟨p,r,hp,fixed,fixJ,avoid,col⟩ := room B small hj dis fresh
  let l := B.rowMove p
  have miss k (hk : k ∉ I) : l k ∉ I := fun h => hk (l.injective (fixed _ h) ▸ h)
  let row := j.hit ∘ l
  have away k (hk : k ∉ I) : row k = l k := ite_eq_right (miss k hk)
  let act (a : M) := (c a).total j l hp
  obtain ⟨good,bg⟩ := h j p hp
  let f : B.Fold := {
    row := row
    atModel := act
    inj := fun a => (c a).total_injective j l hp
    supp := fun {a} => (c a).total_supp j l hp
    obs := by
      intro s x hx
      refine ⟨bg hx.bg,fun a => ?_⟩
      have hm : B.Obs (s.map l.emb) (B.rowAct p x) :=
        (Stage.Subst.refl B).obs_transport hx l (fun i _ => p.label i)
      unfold row act
      rw [Collapse.image_eq,(c a).total_eq j l hp (hx.supp a)]
      exact mt.accept (Collapse.notMem_map j l s hp) (hm.supp a) (hm.accept a)
    refine := by
      intro p'
      obtain ⟨q,hq⟩ := refine_avoiding B small p'
      refine ⟨q,p*(p'*q),fun a x => ?_⟩
      obtain ⟨s,hx⟩ := (m a).cover x
      refine ((c a).total_away j l hp ((m a).move_mem (B.rowMove (p'*q)) hx) ?_).trans
        ((m a).move_mul l (B.rowMove (p'*q)) x).symm
      intro i hi
      obtain ⟨k,-,rfl⟩ := Finset.mem_map.mp hi
      exact miss _ (hq k) }
  refine ⟨f,j.row,good,?_,?_,?_⟩
  · have fixes : f.Fixes (Set.range r) := by
      have lp (k) (hk : k ∈ Set.range r) : l k = k ∧ k ∉ I := by
        obtain ⟨_,rfl⟩ := hk
        exact ⟨col _,avoid _⟩
      refine ⟨fun k hk => (away k (lp k hk).2).trans (lp k hk).1, ?_⟩
      intro a s x hs hx
      exact ((c a).total_away j l hp hx (fun k hk => miss _ (lp _ (hs hk)).2)).trans
        (((m a).move_congr (q := 1) hx (fun k hk => (lp _ (hs hk)).1)).trans ((m a).move_one _))
    have sub : J ⊆ Set.range r := fun k hk => ⟨k,fixJ k hk⟩
    refine ⟨?_,fresh,fun k hk e => hp k ((away k hk).symm.trans e),
      fun k hk t ht e => l.injective (((away k hk).symm.trans e).trans (away t ht)),
      ⟨fun k hk => fixes.row k (sub hk), fun hs => fixes.fixed (hs.trans sub)⟩,
      ⟨r,fixJ,fixes⟩⟩
    intro k hk
    change j.hit (p k) = _
    rw [fixed k hk, Socket.hit, ite_eq_left hk]
  · intro s x hx agr
    refine ⟨bg hx.bg, ?_⟩
    intro a
    have agree : S.Agrees a (B.rowAct p x a) := by
      intro t y hy
      have e : (m a).move l y = y :=
        ((m a).move_congr (q := 1) (S.good hy).supp
          (fun k hk => fixed _ (S.inside hy hk))).trans ((m a).move_one _)
      rw [← e]
      exact (agr a hy).map ((m a).move l)
    suffices g : B.Good (s.image row) a (s.image row) (act a (x a)) from g.seed
    unfold row act
    rw [Collapse.image_eq,(c a).total_eq j l hp (hx.supp a)]
    exact mt.good (Collapse.notMem_map j l s hp) ((hx.move p).good a) agree
  · intro s x hx sub stock
    refine ⟨bg hx,fun a => ?_⟩
    change B.Accept (s.image row) a (act a (x a))
    have e : ∀ k ∈ s, l k = (1 : P.Move) k := fun k hk => fixed k (sub hk)
    unfold row act
    rw [Collapse.image_eq,(c a).total_eq j l hp (B.valid hx a),
      (m a).move_congr (B.valid hx a) e,(m a).move_one,
      Place.map_congr s e, Place.map_one]
    exact mt.stock (fun hh => j.fresh (sub hh)) (stock a)

theorem merges (B : Stage m) (ok : Policy m)
    (supply : ∀ I : Set P.I, #I ≤ 𝔠 → ∃ (w : W) (c : System m I w), Handles B ok c) :
    B.Merges (fun f => ok f.row f.atModel) where
  pack I _ hi hj d := by
    let S : Stock B I :=
      ⟨fun _ _ _ => False, fun h => h.elim, fun h => h.elim, fun h => h.elim⟩
    obtain ⟨_,_,h⟩ := supply I hi
    obtain ⟨_,_,good,merged,u,-⟩ := merge h (hi.trans_lt P.large) hj d S
    exact ⟨_,_,good,merged, fun _ _ s => u s (fun _ _ _ h => h.elim)⟩
  return_ A I _ hi hj d := by
    let S : Stock B I := {
      mem := fun a s y => ↑s ⊆ I ∧ ∃ x ∈ A.alg, B.Safe s x ∧ x a = y
      inside := fun h => h.1
      good := by
        rintro _ _ _ ⟨-,x,-,hx,rfl⟩
        exact hx.good _
      commute := by
        rintro a _ _ _ _ ⟨-,x,hx,-,rfl⟩ ⟨-,y,hy,-,rfl⟩
        exact congrFun (A.commute hx hy) a }
    obtain ⟨_,_,h⟩ := supply I hi
    obtain ⟨_,_,good,merged,u,v⟩ := merge h (hi.trans_lt P.large) hj d S
    refine ⟨_,_,good,merged, fun _ _ hx sx => u sx ?_, fun _ x hx sx sub =>
      v sx.bg sub (fun _ => ⟨sub,x,hx,sx,rfl⟩)⟩
    rintro a _ _ ⟨-,_,hy,-,rfl⟩
    exact congrFun (A.commute hy hx) a
