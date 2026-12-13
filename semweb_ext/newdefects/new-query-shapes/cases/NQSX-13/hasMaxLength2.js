function hasMaxLength($value, $maxLen2) {
	if($value.isLiteral()) {
		return $value.lex.length <= $maxLen2.lex;
	}
	else if($value.isURI()) {
		return $value.uri.length <= $maxLen2.lex;
	}
	else { // Blank node
		return false;
	}
}
