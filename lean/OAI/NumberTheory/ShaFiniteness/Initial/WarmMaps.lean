module
public import OAI.NumberTheory.ShaFiniteness.Initial.WarmRange

/-!
# Local integrality
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Tile
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Play
variable {u : Port} {s : Stamp} (t : Tile u s) (v : FinPlace u.d.K)

private theorem warm_maps {m : Mode} (hm : Plain m)
    (l : (u.rc.hot v).Link (u.z.Y (lip s) (std v.1) m) (t.loc v))
    (align : ∀ {A : u.d.Bop}, A.Rat → u.Flies (lip s) v.1 m .sep A →
      t.Agrees v A (l.map (t.deep v) (u.playY _ _ _ _ A)))
    {T : u.d.Bop} (h : T.Rat) (g : u.Preserves v.1 m T v.2) :
    (t.warm v T).Sends l.base l.base := by
  obtain ⟨d,hd,c₀⟩ := u.flies_clear (lip s) v.1 h
  have c := u.flies_from _ _ hm c₀
  have a := u.flies_factor _ _ (u.lip_live s) hm h hd c g
  have b := congrArg (l.map (t.deep v)) a
  have p := u.mint_rat v.1 d
  have pe : l.map l ((u.venue.panels v.1).proj v.2 _) = (t.loc v).id := u.rc.panel v l
  rw [l.map_comp l, l.map_comp l, ←(align (p.mul h) c).eq,
    ←(align p (u.flies_to _ _ hm (u.flies_mint _ _ _ hd))).eq, pe,
    t.warm_mul v p h] at b
  obtain ⟨e,he⟩ := t.warm_iso v hd
  rw [←he] at b
  intro x hx
  have hb := e.bijective.1 (congrArg (fun f => f x) b)
  rw [show (t.warm v T) x = _ from hb]
  exact l.sends l _ hx

theorem enf_maps {T : u.d.Bop} (h : T.Rat) (k : T.IntegralAt v.2) :
    (t.warm v T).Sends (t.enf v) (t.enf v) := by
  rw [←t.deep_base]
  have ne : Mode.sep ≠ Mode.canon := by standardize; simp
  exact t.warm_maps v (.inr rfl) _ (t.agrees_sep v) h ⟨k,fun e => (ne e).elim⟩

theorem base_maps {T : u.d.Bop} (h : T.Rat) (k : T.IntegralAt v.2) (m : T.BlockConst v.2) :
    (t.warm v T).Sends (t.base v) (t.base v) := by
  rw [←t.hot_base]
  exact t.warm_maps v (.inl rfl) _ (t.agrees_cross v) h ⟨k,fun _ => m⟩

end OAI.NumberTheory.ShaFiniteness.Init.Tile
